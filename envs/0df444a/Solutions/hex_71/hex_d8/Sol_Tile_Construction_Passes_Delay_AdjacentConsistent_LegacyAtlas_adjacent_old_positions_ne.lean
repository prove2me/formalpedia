-- Prove2me | solution 1 for Tile.Construction.Passes.Delay.AdjacentConsistent.LegacyAtlas.adjacent_old_positions_ne
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-25T20:42:23.03391+00:00
-- url     : https://prove2.me/submissions/ffb7e246-b27f-4a54-ac60-1c28d5f42016

import Definitions.hex_f4.hex_3b.Def_Tile_Construction_Passes_Delay_AdjacentConsistent
import Definitions.hex_68.hex_6f.Def_Tile_Construction_Arm_Trajectory_grp
import Theorems.hex_31.hex_ae.Thm_Tile_Construction_Passes_Delay_Stage_apart_st_st
import Theorems.hex_a1.hex_5d.Thm_Tile_Construction_Passes_Delay_Stage_apart_st_seg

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

theorem run_length : ∀ (s : DState) (w : List Bool),
    (run s w).1.length = w.length
  | _, [] => rfl
  | s, b :: w => by simp [run, run_length (delta s b).2 w]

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

theorem stageRow_length (w : List Bool) : ∀ g,
    (stageRow w g).length = w.length
  | 0 => rfl
  | g + 1 => by simp [stageRow, run_length, stageRow_length w g]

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

/-- **The stage stops exactly at pass `p_{L-1}`.**  Every earlier pass exposes
a continuing key (idle, or a non-final deposit); pass `p_{L-1}` exposes the
final deposit of the header bit `1`.  The stage has `delayPasses L` passes. -/
theorem stage_stop (w : List Bool) (hw : w.head? = some true) (hL : 2 ≤ w.length) :
    (∀ g < phasePass (w.length - 1), ∃ ph,
      passKey w g = .idle ph ∨ ∃ b f, passKey w g = .deposit ph b f false) ∧
    passKey w (phasePass (w.length - 1)) =
      .deposit (phasePass (w.length - 1) % 32) true false true := by
  obtain ⟨hdep, hidle⟩ := stage_keys w hw hL
  constructor
  · intro g hg
    by_cases hout : phasePass (outsBefore g) = g
    · have hm : outsBefore g < w.length - 1 := by
        have := outsBefore_le_last w g hg.le
        rcases Nat.lt_or_eq_of_le this with h | h
        · exact h
        · exfalso; rw [h] at hout; omega
      have hk := hdep (outsBefore g) (by omega)
      rw [hout] at hk
      have hd : decide (outsBefore g = w.length - 1) = false := decide_eq_false (by omega)
      rw [hd] at hk
      exact ⟨g % 32, Or.inr ⟨_, _, hk⟩⟩
    · exact ⟨g % 32, Or.inl (hidle g hg.le hout)⟩
  · have := hdep (w.length - 1) (by omega)
    rw [this]
    have h0 : w.length - 1 - (w.length - 1) = 0 := by omega
    have hm0 : decide (w.length - 1 = 0) = false := decide_eq_false (by omega)
    rw [h0, ← List.head?_eq_getElem?, hw, hm0]
    simp

end Tile.Construction.Passes.Delay.Word



end

-- source: Tile.Construction.Passes.Fan.Station
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StructuralReader

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

end Tile.Construction.Passes.Fan.StructuralReader

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

/-- Axis interpolation keeps the first coordinate between its endpoints. -/
theorem axisSegment_x_between (a b q : Pt) (hq : q ∈ axisSegment a b) :
    min a.1 b.1 ≤ q.1 ∧ q.1 ≤ max a.1 b.1 := by
  by_cases hx0 : b.1 - a.1 = 0
  · have hab : a.1 = b.1 := by omega
    by_cases hy0 : b.2.1 - a.2.1 = 0
    · have hq' : q ∈ (List.range (b.2.2 - a.2.2).natAbs).map (fun i =>
          (a.1, a.2.1,
            a.2.2 + (if 0 < b.2.2 - a.2.2 then 1 else -1) * ((i + 1 : Nat) : Int))) := by
        simpa [axisSegment, hx0, hy0] using hq
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq'
      simp [hab]
    · have hq' : q ∈ (List.range (b.2.1 - a.2.1).natAbs).map (fun i =>
          (a.1,
            a.2.1 + (if 0 < b.2.1 - a.2.1 then 1 else -1) * ((i + 1 : Nat) : Int),
            a.2.2)) := by
        simpa [axisSegment, hx0, hy0] using hq
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq'
      simp [hab]
  · by_cases hp : 0 < b.1 - a.1
    · have hablt : a.1 < b.1 := by omega
      have hq' : q ∈ (List.range (b.1 - a.1).natAbs).map (fun i =>
          (a.1 + ((i + 1 : Nat) : Int), a.2.1, a.2.2)) := by
        simpa [axisSegment, hx0, hablt] using hq
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq'
      have hn : i < (b.1 - a.1).natAbs := List.mem_range.mp hi
      have hn' : (i : Int) < ((b.1 - a.1).natAbs : Int) := by omega
      rw [Int.natAbs_of_nonneg (le_of_lt hp)] at hn'
      omega
    · have hneg : b.1 - a.1 < 0 := by omega
      have hablt : ¬a.1 < b.1 := by omega
      have hq' : q ∈ (List.range (b.1 - a.1).natAbs).map (fun (i : Nat) =>
          (a.1 + (-1 + -(i : Int)), a.2.1, a.2.2)) := by
        simpa [axisSegment, hx0, hablt] using hq
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq'
      have hn := List.mem_range.mp hi
      have hn' : (i : Int) < ((b.1 - a.1).natAbs : Int) := by omega
      rw [show b.1 - a.1 = -(a.1 - b.1) by ring, Int.natAbs_neg,
        Int.natAbs_of_nonneg (by omega)] at hn'
      omega

end Tile.Construction.Passes.Fan.StructuralGuide

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StructuralExcursion

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.StructuralMachine

end Tile.Construction.Passes.Fan.StructuralExcursion

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StructuralStore

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralMachine

end Tile.Construction.Passes.Fan.StructuralStore

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StructuralReturn

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralMachine

open Tile.Construction.Passes.Fan.StructuralStore

open Tile.Construction.Passes.Fan.StructuralGuide

end Tile.Construction.Passes.Fan.StructuralReturn

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.Station

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralMachine

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.StructuralExcursion

open Tile.Construction.Passes.Fan.StructuralStore

open Tile.Construction.Passes.Fan.StructuralReturn

open Tile.Construction.Passes.Fan.StructuralReader

end Tile.Construction.Passes.Fan.Station



end

-- source: Tile.Construction.Passes.Delay.RouteFacts
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.StructuralRouteTranslate

open Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Delay.StructuralRoutePrefix

theorem toward_shiftX (d : Int) (a b : Pt) :
    Tile.Construction.Passes.Fan.StructuralGuide.toward (shiftX d a) (shiftX d b) =
      Tile.Construction.Passes.Fan.StructuralGuide.toward a b := by
  have hp : b.1 + d = a.1 + d + 1 ↔ b.1 = a.1 + 1 := by omega
  have hm : b.1 + d = a.1 + d - 1 ↔ b.1 = a.1 - 1 := by omega
  simp only [Tile.Construction.Passes.Fan.StructuralGuide.toward, shiftX, hp, hm]
  rfl

theorem serialTile_shiftX (d : Int) (xs : List Pt) (producer : Pt)
    (incoming : Tile.Construction.Passes.Delay.Core.Label)
    (edge : Nat → Tile.Construction.Passes.Delay.Core.Label)
    (finalPort : Option (Direction 3 × Tile.Construction.Passes.Delay.Core.Label))
    (i : Fin xs.length) :
    serialTile (xs.map (shiftX d)) (shiftX d producer) incoming edge finalPort
      ⟨i.val, by simpa using i.isLt⟩ =
    serialTile xs producer incoming edge finalPort i := by
  have hp (j : Fin xs.length) :
      point (xs.map (shiftX d)) ⟨j.val, by simpa using j.isLt⟩ =
        shiftX d (point xs j) := by simp [point]
  have hprior :
      prior (xs.map (shiftX d)) (shiftX d producer)
        ⟨i.val, by simpa using i.isLt⟩ = shiftX d (prior xs producer i) := by
    unfold prior
    split_ifs <;> simp [point]
  funext e
  simp only [serialTile, List.length_map, hp, hprior, toward_shiftX]
  split_ifs <;> simp only [point, List.getElem_map, toward_shiftX]
  rfl

theorem serialTile_cast (xs ys : List Pt) (h : xs = ys) (producer : Pt)
    (incoming : Tile.Construction.Passes.Delay.Core.Label)
    (edge : Nat → Tile.Construction.Passes.Delay.Core.Label)
    (finalPort : Option (Direction 3 × Tile.Construction.Passes.Delay.Core.Label))
    (i : Fin xs.length) :
    serialTile xs producer incoming edge finalPort i =
    serialTile ys producer incoming edge finalPort
      ⟨i.val, by simpa only [← h] using i.isLt⟩ := by
  subst ys
  rfl

/-- A lower-route tile depends on the semantic path index, never its column. -/
theorem lowerTile_eq (μ : Mode) (p : Parity) (k : DKey)
    (first : Bool) (x : Int) (i : Fin (lowerPoints x 0 first).length) :
    Tile.Construction.Passes.Delay.StructuralRouteContinuation.lowerTile μ p k first x 0 i =
    Tile.Construction.Passes.Delay.StructuralRouteContinuation.lowerTile μ p k first 31 0
      ⟨i.val, by simpa only [lowerPoints_length first x] using i.isLt⟩ := by
  have hp := lowerPoints_shiftX first 31 (x - 31)
  have hx : (31 : Int) + (x - 31) = x := by omega
  simp only [hx] at hp
  change serialTile (lowerPoints x 0 first) (x,8,5)
    (.route μ p k (.lowerStart first))
    (fun n => .route μ p k (.lowerEdge first n))
    (some (xm, .west ⟨μ,p,k,.entrance⟩)) i = _
  have h := serialTile_shiftX (x - 31) (lowerPoints 31 0 first) (31,8,5)
    (.route μ p k (.lowerStart first))
    (fun n => .route μ p k (.lowerEdge first n))
    (some (xm, .west ⟨μ,p,k,.entrance⟩))
    ⟨i.val, by simpa only [lowerPoints_length first x] using i.isLt⟩
  simp only [shiftX, hx] at h
  exact (serialTile_cast _ _ hp.symm _ _ _ _ _).symm.trans h

theorem shiftX_injective (d : Int) : Function.Injective (shiftX d) := by
  intro a b h
  rcases a with ⟨ax, ay, az⟩
  rcases b with ⟨bx, byCoord, bz⟩
  simp only [shiftX, Prod.mk.injEq] at h ⊢
  omega

theorem cleanAfter_shiftX (d : Int) (previous : Pt) (xs : List Pt) :
    cleanAfter (shiftX d previous) (xs.map (shiftX d)) =
      (cleanAfter previous xs).map (shiftX d) := by
  induction xs generalizing previous with
  | nil => rfl
  | cons q rest ih =>
      by_cases h : q = previous
      · subst q
        simp [cleanAfter, ih]
      · have h' : shiftX d q ≠ shiftX d previous :=
          fun eq => h ((shiftX_injective d) eq)
        simp [cleanAfter, h, h', ih]

theorem cleanCorners_shiftX (d : Int) (xs : List Pt) :
    cleanCorners (xs.map (shiftX d)) =
      (cleanCorners xs).map (shiftX d) := by
  cases xs with
  | nil => rfl
  | cons q rest => simp [cleanCorners, cleanAfter_shiftX]

theorem tailPoints_shiftX (x d : Int) (fromZ1 : Bool) :
    tailPoints (x + d) 0 fromZ1 =
      (tailPoints x 0 fromZ1).map (shiftX d) := by
  have hc :
      ([(x+d,2,if fromZ1 then 1 else 0), (x+d,2,5),
        (x+d+1,2,5), (x+d+1,8,5)] : List Pt) =
      ([(x,2,if fromZ1 then 1 else 0), (x,2,5),
        (x+1,2,5), (x+1,8,5)] : List Pt).map (shiftX d) := by
    cases fromZ1 <;> simp [shiftX, add_assoc, add_comm, add_left_comm]
  unfold tailPoints
  simp only [zero_add]
  rw [hc, polyline_shiftX]

theorem excursionCorners_shiftX (x d v : Int)
    (bit first final : Bool) :
    excursionCorners (x + d) 0 v bit first final =
      (excursionCorners x 0 v bit first final).map (shiftX d) := by
  cases bit <;> cases first <;> cases final <;>
    simp [excursionCorners, shiftX, add_assoc, add_comm, add_left_comm] <;>
    omega

theorem excursionPoints_shiftX (x d : Int) (phase : Nat)
    (bit first final : Bool) :
    excursionPoints (x + d) 0 phase bit first final =
      (excursionPoints x 0 phase bit first final).map (shiftX d) := by
  unfold excursionPoints
  rw [excursionCorners_shiftX, cleanCorners_shiftX, polyline_shiftX]

theorem prefixPoints_shiftX (x d : Int) (k : DKey) :
    prefixPoints (x + d) 0 k =
      (prefixPoints x 0 k).map (shiftX d) := by
  cases k with
  | idle phase => simpa [prefixPoints] using tailPoints_shiftX x d false
  | deposit phase bit first final =>
      cases final <;>
        simp [prefixPoints, excursionPoints_shiftX, tailPoints_shiftX,
          List.map_append, List.map_drop]
  | dormant => rfl

theorem prefixPoints_length (x : Int) (k : DKey) :
    (prefixPoints x 0 k).length = (prefixPoints 31 0 k).length := by
  have h := congrArg List.length (prefixPoints_shiftX 31 (x - 31) k)
  simpa using h

theorem prefixTile_eq (μ : Mode) (p : Parity) (k : DKey)
    (x : Int) (i : Fin (prefixPoints x 0 k).length) :
    prefixTile μ p k x 0 i =
      prefixTile μ p k 31 0
        ⟨i.val, by simpa only [prefixPoints_length x k] using i.isLt⟩ := by
  have hp := prefixPoints_shiftX 31 (x - 31) k
  have hx : (31 : Int) + (x - 31) = x := by omega
  simp only [hx] at hp
  change serialTile (prefixPoints x 0 k) (x,1,0)
    (.resetStart μ p (.live k)) (prefixEdge μ p k)
    (prefixFinal μ p k) i = _
  have h := serialTile_shiftX (x - 31) (prefixPoints 31 0 k) (31,1,0)
    (.resetStart μ p (.live k)) (prefixEdge μ p k)
    (prefixFinal μ p k)
    ⟨i.val, by simpa only [prefixPoints_length x k] using i.isLt⟩
  simp only [shiftX, hx] at h
  exact (serialTile_cast _ _ hp.symm _ _ _ _ _).symm.trans h

end Tile.Construction.Passes.Delay.StructuralRouteTranslate

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.StructuralRouteCoverage

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.West (continuing)

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Delay.StructuralRoutePrefix

open Tile.Construction.Passes.Delay.StructuralRouteContinuation

open Tile.Construction.Passes.Delay.StructuralRouteRoles

open Tile.Construction.Passes.Delay.StructuralRouteTranslate

end Tile.Construction.Passes.Delay.StructuralRouteCoverage

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.StructuralRouteEntry

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Delay.StructuralRoutePrefix

open Tile.Construction.Passes.Delay.Station

open Tile.Construction.Passes.Delay.Core

end Tile.Construction.Passes.Delay.StructuralRouteEntry

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.StructuralSerialReceivers

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.StructuralRoutePrefix

end Tile.Construction.Passes.Delay.StructuralSerialReceivers



end

-- source: Tile.Construction.Passes.Delay.SegmentGeometry
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.SegmentGeometry

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Delay.StructuralRoutePrefix

open Tile.Construction.Passes.Delay.StructuralRouteContinuation

theorem segmentPiece_positions (μ : Mode) (p : Parity) (k : DKey) (first : Bool) :
    (segmentPiece μ p k first 31 0).map Prod.fst = segmentPositions first := by
  simp [segmentPiece,lowerPiece,westPiece,segmentPositions,lowerPosition,
    List.map_map,Function.comp_def]

end Tile.Construction.Passes.Delay.SegmentGeometry



end

-- source: Tile.Construction.Passes.Delay.Positions
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.Positions

open Tile.Geometry

open Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.Reader

open Tile.Construction.Passes.Delay.Guide

open Tile.Construction.Passes.Delay.Store

open Tile.Construction.Passes.Delay.Return

open Tile.Construction.Passes.Delay.Station

open Tile.Construction.Passes.Delay.Driver

/-- Project the source store path before checking any coordinate relation. -/
theorem rawStore_positions (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    (rawStorePiece μ p s b).map Prod.fst =
      rawStorePositions p b (delta s b).1 := by
  cases p <;>
    simp only [rawStorePiece, rawStorePositions, evenTerminal, oddTerminal,
      List.map_append, List.map_cons, List.map_nil, List.map_map,
      Function.comp_def, Prod.fst] <;>
    rfl

theorem mapStoreInsertion (y x : Int)
    (xs : List (Position 3 × PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label))
    (change : Position 3 → PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label →
      PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label)
    (bridge : Position 3 × PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label)
    (hbridge : bridge.1 = pos x y 2) :
    (xs.flatMap fun (q,t) =>
      let translated := (northShift y q, change q t)
      if q = pos x y 2 then [bridge,translated] else [translated]).map Prod.fst =
    (xs.map Prod.fst).flatMap (fun q =>
      if q = pos x y 2 then [pos x y 2,northShift y q]
      else [northShift y q]) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
      rcases a with ⟨q,t⟩
      by_cases hq : q = pos x y 2
      · simp only [List.flatMap_cons, hq, ↓reduceIte, List.map_append,
          List.map_cons, List.map_nil, Prod.fst, hbridge, ih]
      · simp only [List.flatMap_cons, hq, ↓reduceIte, List.map_append,
          List.map_cons, List.map_nil, Prod.fst, ih]

theorem nativeStore_positions (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    (nativeStorePiece μ p s b).map Prod.fst =
      nativeStorePositions p b (delta s b).1 := by
  simpa only [nativeStorePiece, nativeStorePositions,
    rawStore_positions, storeBridge] using
    mapStoreInsertion (sourceStoreY (delta s b).1) (storeX p)
      (rawStorePiece μ p s b) (changedStoreTile μ p s b)
      (storeBridge μ p s b) rfl

theorem mapReturnInsertion {α : Type}
    (xs : List α) (point : α → Position 3)
    (tile : α → PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label)
    (cross : α → Bool)
    (bridge : Position 3 × PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label) :
    (xs.flatMap fun i =>
      let translated := (point i, tile i)
      if cross i then [translated, bridge] else [translated]).map Prod.fst =
    xs.flatMap (fun i => if cross i then [point i, bridge.1] else [point i]) := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
      cases hc : cross i <;>
        simp [List.flatMap_cons, hc, List.map_append, ih]

theorem nativeReturn_positions (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    (nativeReturnPiece μ p s b).map Prod.fst =
      nativeReturnPositions p (delta s b).1 := by
  simp only [nativeReturnPiece, List.map_append]
  rw [show (nativeReturnPath μ p s b).map Prod.fst =
      returnPathPositions p (delta s b).1 by
    simpa only [nativeReturnPath, returnPathPositions, returnBridge] using
      mapReturnInsertion
        (List.finRange (returnPoints p (delta s b).1).length)
        (fun i => let q := returnPoint p (delta s b).1 i;
          northShift (sourceStoreY (delta s b).1) (pos q.1 q.2.1 q.2.2))
        (changedReturnTile μ p s b)
        (crossesDown p (delta s b).1)
        (returnBridge μ p s b)]
  cases p <;>
    simp [nativeReturnPositions, oddLoTail, evenLoTail]

theorem localMoves_positions (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    (localMoves μ p s b).map Prod.fst =
      stationPositions p b (delta s b).1 := by
  simp only [localMoves, stationPiece, nativeStationPiece,
    List.map_append, List.map_cons, List.map_nil, Prod.fst]
  rw [nativeStore_positions, nativeReturn_positions]
  rfl

end Tile.Construction.Passes.Delay.Positions



end

-- source: Tile.Construction.Passes.Delay.StageGeometry
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.Control

end Tile.Construction.Passes.Delay.Control

namespace Tile.Construction.Passes.Delay.StageGeometry

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Delay.StructuralRoutePrefix

open Tile.Construction.Passes.Delay.StructuralRouteContinuation

open Tile.Construction.Passes.Delay.SegmentGeometry

open Tile.Construction.Passes.Delay.Positions

theorem prefixPiece_positions (μ : Mode) (p : Parity) (k : DKey) :
    (prefixPiece μ p k 31 0).map Prod.fst = serialPrefixPositions k := by
  simp [prefixPiece,serialPrefixPositions,pointPosition,List.map_map,Function.comp_def]

theorem headPiece_positions (μ : Mode) (p : Parity) (k : DKey)
    (next : Tile.Construction.Passes.Delay.Core.Label) :
    (headPiece μ p k next (-1) 0).map Prod.fst = headGeom := by
  simp [headPiece,headGeom,pointPosition,List.map_map,Function.comp_def]

theorem reader_bound (b : Bool) : Bounded (-1) (readerPositions b) := by
  unfold Bounded
  cases b <;> decide

theorem store_bound (p : Parity) (b w : Bool) :
    Bounded (-1) (nativeStorePositions p b w) := by
  unfold Bounded
  cases p <;> cases b <;> cases w <;> decide

theorem return_bound (p : Parity) (w : Bool) :
    Bounded (-1) (nativeReturnPositions p w) := by
  unfold Bounded
  cases p <;> cases w <;> decide

theorem guide_bound : Bounded (-1) guidePositions := by
  unfold Bounded
  decide

/-- The station rectangle follows componentwise from its source paths.
Parity and bit cases are confined to each small coordinate component. -/
theorem station_bound (p : Parity) (b w : Bool) :
    Bounded (-1) (stationPositions p b w) := by
  intro q hq
  simp only [stationPositions,List.mem_append,List.mem_singleton,or_assoc] at hq
  rcases hq with hr | hs | ht | hg | hf
  · exact reader_bound b q hr
  · exact store_bound p b w q hs
  · exact return_bound p w q ht
  · exact guide_bound q hg
  · subst q; decide

theorem segment_bound (first : Bool) : Bounded (-1) (segmentPositions first) := by
  unfold Bounded
  cases first <;> decide

theorem head_bound : Bounded (-1) headGeom := by unfold Bounded; decide

/-- Scheduled output phases place the deposit offset between 1 and 17.
This arithmetic fact is checked on the source 32-phase controller only. -/
theorem depositOffset_bounds : ∀ ph : Fin 32, outputPhase ph = true →
    1 ≤ depositOffset ph.val ∧ depositOffset ph.val ≤ 17 := by decide

/-- Axis interpolation also stays between the endpoint y coordinates.
When x changes, y is constant; otherwise exchange x and y and reuse the
source interpolation theorem. -/
theorem axisSegment_y_between (a b q : Pt)
    (hq : q ∈ Tile.Construction.Passes.Fan.StructuralGuide.axisSegment a b) :
    min a.2.1 b.2.1 ≤ q.2.1 ∧ q.2.1 ≤ max a.2.1 b.2.1 := by
  by_cases hx : b.1-a.1 = 0
  · have hswap : (Tile.Construction.Passes.Fan.StructuralGuide.axisSegment a b).map swapXY =
        Tile.Construction.Passes.Fan.StructuralGuide.axisSegment (swapXY a) (swapXY b) := by
      simp [Tile.Construction.Passes.Fan.StructuralGuide.axisSegment,swapXY,hx,List.map_map,
          Function.comp_def]
      split_ifs <;> simp [List.map_map,Function.comp_def,swapXY]
    have hm := List.mem_map_of_mem (f := swapXY) hq
    rw [hswap] at hm
    exact Tile.Construction.Passes.Fan.StructuralGuide.axisSegment_x_between _ _ _ hm
  · have hm : q ∈ (List.range (b.1-a.1).natAbs).map (fun i =>
        (a.1 + (if 0 < b.1-a.1 then 1 else -1) * ((i+1 : Nat) : Int),
          a.2.1,a.2.2)) := by
      simpa [Tile.Construction.Passes.Fan.StructuralGuide.axisSegment,hx] using hq
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hm
    exact ⟨min_le_left _ _,le_max_left _ _⟩

/-- A source polyline stays in every rectangle containing its corners.
The proof is independent of path length and of DELAY control labels. -/
theorem polyline_xy_bounds (xs : List Pt) (xlo xhi ylo yhi : Int) :
    (∀ q ∈ xs, xlo ≤ q.1 ∧ q.1 ≤ xhi ∧ ylo ≤ q.2.1 ∧ q.2.1 ≤ yhi) →
    ∀ q ∈ Tile.Construction.Passes.Fan.StructuralGuide.polyline xs,
      xlo ≤ q.1 ∧ q.1 ≤ xhi ∧ ylo ≤ q.2.1 ∧ q.2.1 ≤ yhi := by
  induction xs with
  | nil => simp [Tile.Construction.Passes.Fan.StructuralGuide.polyline]
  | cons a xs ih =>
    intro h q hq
    cases xs with
    | nil =>
      simp only [Tile.Construction.Passes.Fan.StructuralGuide.polyline,List.mem_singleton] at hq
      subst q
      exact h a (by simp)
    | cons b rest =>
      simp only [Tile.Construction.Passes.Fan.StructuralGuide.polyline,List.mem_cons,
          List.mem_append,or_assoc] at hq
      rcases hq with rfl | hs | ht
      · exact h q (by simp)
      · have ha := h a (by simp)
        have hb := h b (by simp)
        have hx := Tile.Construction.Passes.Fan.StructuralGuide.axisSegment_x_between a b q hs
        have hy := axisSegment_y_between a b q hs
        have hxl := le_min ha.1 hb.1
        have hxu := max_le ha.2.1 hb.2.1
        have hyl := le_min ha.2.2.1 hb.2.2.1
        have hyu := max_le ha.2.2.2 hb.2.2.2
        omega
      · exact ih (fun r hr => h r (List.mem_cons_of_mem a hr))
          q (List.mem_of_mem_drop ht)

theorem mem_cleanAfter (previous : Pt) (xs : List Pt) {q : Pt}
    (hq : q ∈ cleanAfter previous xs) : q ∈ xs := by
  induction xs generalizing previous with
  | nil => simp [cleanAfter] at hq
  | cons a rest ih =>
    simp only [cleanAfter] at hq
    split_ifs at hq
    · exact List.mem_cons_of_mem _ (ih _ hq)
    · rcases List.mem_cons.mp hq with heq | hr
      · exact List.mem_cons.mpr (Or.inl heq)
      · exact List.mem_cons_of_mem _ (ih _ hr)

theorem mem_cleanCorners (xs : List Pt) {q : Pt}
    (hq : q ∈ cleanCorners xs) : q ∈ xs := by
  cases xs with
  | nil => simp [cleanCorners] at hq
  | cons a rest =>
    rcases List.mem_cons.mp hq with heq | hr
    · exact List.mem_cons.mpr (Or.inl heq)
    · exact List.mem_cons_of_mem _ (mem_cleanAfter a rest hr)

/-- Bounds of the source excursion corners, with the first-pass cap
restricted to its actual offset 17.  No path cells are enumerated. -/
theorem excursionCorners_bounds (v : Int) (bit first final : Bool)
    (hvlo : 1 ≤ v) (hvhi : v ≤ 17) (hfirst : first = true → v = 17) :
    ∀ q ∈ excursionCorners 31 0 v bit first final,
      -3 ≤ q.1 ∧ q.1 ≤ 51 ∧ (if first then -15 else -1) ≤ q.2.1 ∧ q.2.1 ≤ 25 := by
  cases bit <;> cases first <;> cases final <;>
    simp [excursionCorners] at hfirst ⊢ <;> omega

theorem excursionPoints_bounds (ph : Nat) (bit first final : Bool)
    (hvlo : 1 ≤ depositOffset ph) (hvhi : depositOffset ph ≤ 17)
    (hfirst : first = true → depositOffset ph = 17) :
    ∀ q ∈ excursionPoints 31 0 ph bit first final,
      -3 ≤ q.1 ∧ q.1 ≤ 51 ∧ (if first then -15 else -1) ≤ q.2.1 ∧ q.2.1 ≤ 25 := by
  apply polyline_xy_bounds
  intro q hq
  exact excursionCorners_bounds _ _ _ _ hvlo hvhi hfirst q (mem_cleanCorners _ hq)

theorem tailPoints_bounds (fromZ1 : Bool) :
    ∀ q ∈ tailPoints 31 0 fromZ1,
      -3 ≤ q.1 ∧ q.1 ≤ 51 ∧ -1 ≤ q.2.1 ∧ q.2.1 ≤ 25 := by
  cases fromZ1 <;> decide

/-- The actual controller supplies both the coordinate offset bounds and
the exceptional first/final conditions needed by stage geometry. -/
theorem keyOf_deposit_conditions (s : DState) (ph : Nat) (bit first final : Bool)
    (hkey : keyOf s = .deposit ph bit first final) :
    1 ≤ depositOffset ph ∧ depositOffset ph ≤ 17 ∧
    (first = true → depositOffset ph = 17) ∧
    (final = true → bit = true ∧ first = false) := by
  rcases s with ⟨sv,hvalid⟩
  cases sv with
  | idle n => simp [keyOf] at hkey
  | output n f held seen =>
    by_cases hguard : (!seen && (!held || f)) = true
    · simp [keyOf,hguard] at hkey
    · have heq : DKey.deposit n.val held f (!seen) = .deposit ph bit first final := by
        simpa [keyOf,hguard] using hkey
      have hh : n.val = ph ∧ held = bit ∧ f = first ∧ (!seen) = final := by
        simpa only [DKey.deposit.injEq] using heq
      rcases hh with ⟨hph,hbit,hfirst,hfinal⟩
      subst ph; subst bit; subst first; subst final
      have hv : outputPhase n = true ∧ (!f || n.val == 0) = true := by
        simpa only [valid,Bool.and_eq_true] using hvalid
      have hb := depositOffset_bounds n hv.1
      refine ⟨hb.1,hb.2,?_,?_⟩
      · intro hf
        have hn : n.val = 0 := by simpa [hf] using hv.2
        simp [depositOffset,hn]
      · intro hfinal
        cases f <;> cases held <;> cases seen <;> simp_all

theorem prefixPoints_bounds (k : DKey)
    (hdep : ∀ ph bit first final, k = .deposit ph bit first final →
      1 ≤ depositOffset ph ∧ depositOffset ph ≤ 17 ∧
      (first = true → depositOffset ph = 17)) :
    ∀ q ∈ prefixPoints 31 0 k,
      -3 ≤ q.1 ∧ q.1 ≤ 51 ∧ (if k.first then -15 else -1) ≤ q.2.1 ∧ q.2.1 ≤ 25 := by
  cases k with
  | dormant => simp [prefixPoints]
  | idle ph => exact tailPoints_bounds false
  | deposit ph bit first final =>
    have hd := hdep ph bit first final rfl
    have he := excursionPoints_bounds ph bit first final hd.1 hd.2.1 hd.2.2
    intro q hq
    cases final
    · simp only [prefixPoints,Bool.false_eq_true,if_false,List.mem_append] at hq
      rcases hq with hex | ht
      · exact he q hex
      · have h := tailPoints_bounds true q (List.mem_of_mem_drop ht)
        change -3 ≤ q.1 ∧ q.1 ≤ 51 ∧ (if first then -15 else -1) ≤ q.2.1 ∧ q.2.1 ≤ 25
        cases first <;> simp_all <;> omega
    · exact he q hq

theorem serial_prefix_bound (s : DState) :
    Bounded (if (keyOf s).first then -15 else -1)
      (serialPrefixPositions (keyOf s)) := by
  have hp := prefixPoints_bounds (keyOf s) (fun ph bit first final hk => by
    have h := keyOf_deposit_conditions s ph bit first final hk
    exact ⟨h.1,h.2.1,h.2.2.1⟩)
  intro q hq
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hq
  have h := hp _ (List.getElem_mem i.isLt)
  simpa [pointPosition,point,pos] using h

/-- The source continuing prefix, including its final fork, satisfies the
stage rectangle for every actual source control state. -/
theorem prefix_bound (s : DState) :
    Bounded (if (keyOf s).first then -15 else -1) (prefixGeom (keyOf s)) := by
  intro q hq
  unfold prefixGeom at hq
  split_ifs at hq
  · rcases List.mem_append.mp hq with hs | hf
    · exact serial_prefix_bound s q hs
    · simp only [List.mem_singleton] at hf
      subst q
      cases (keyOf s).first <;> decide
  · simp at hq

/-- Final output controls cannot carry the first-pass cap.  Thus their
gate paths satisfy the ordinary y lower bound, not the first-prefix bound. -/
theorem gate_bound (s : DState) : Bounded (-1) (zGeom (keyOf s)) := by
  intro q hq
  by_cases hf : (keyOf s).final = true
  · rw [zGeom,if_pos hf] at hq
    have hfirst : (keyOf s).first = false := by
      cases hk : keyOf s with
      | dormant => simp [hk,DKey.final] at hf
      | idle ph => simp [hk,DKey.final] at hf
      | deposit ph bit first final =>
        have hc := keyOf_deposit_conditions s ph bit first final hk
        have hz : final = true := by simpa [hk,DKey.final] using hf
        simpa [hk,DKey.first] using (hc.2.2.2 hz).2
    have h := serial_prefix_bound s q hq
    simpa [hfirst] using h
  · simp [zGeom,hf] at hq

/-- Consecutive scheduled output phases can only start at offsets 1 or 2.
This is arithmetic on the 32-phase controller, independent of route cells. -/
theorem consecutive_output_offset : ∀ ph : Fin 32, outputPhase ph = true →
    outputPhase ⟨(ph.val + 1) % 32, Nat.mod_lt _ (by omega)⟩ = true →
    depositOffset ph.val ≤ 2 := by decide

/-- A deposit key retains the valid source state's scheduled phase. -/
theorem keyOf_deposit_phase (s : DState) (ph : Nat) (bit first final : Bool)
    (hkey : keyOf s = .deposit ph bit first final) :
    ∃ hph : ph < 32, outputPhase ⟨ph,hph⟩ = true := by
  rcases s with ⟨sv,hvalid⟩
  cases sv with
  | idle n => simp [keyOf] at hkey
  | output n f held seen =>
    by_cases hguard : (!seen && (!held || f)) = true
    · simp [keyOf,hguard] at hkey
    · have heq : DKey.deposit n.val held f (!seen) = .deposit ph bit first final := by
        simpa [keyOf,hguard] using hkey
      have hp : n.val = ph := (DKey.deposit.inj heq).1
      subst ph
      refine ⟨n.isLt,?_⟩
      have hv : outputPhase n = true ∧ (!f || n.val == 0) = true := by
        simpa only [valid,Bool.and_eq_true] using hvalid
      exact hv.1

/-- Continuing excursions reach at most one cell above the output offset.
The first-pass cap extends downward and does not change this bound. -/
theorem excursion_upper (ph : Nat) (bit first : Bool) (U : Int)
    (hvlo : 1 ≤ depositOffset ph) (hvhi : depositOffset ph ≤ 17)
    (hfirst : first = true → depositOffset ph = 17)
    (hU : 8 ≤ U) (hvU : depositOffset ph + 1 ≤ U) :
    ∀ q ∈ excursionPoints 31 0 ph bit first false, q.2.1 ≤ U := by
  have hc : ∀ q ∈ excursionCorners 31 0 (depositOffset ph) bit first false,
      q.2.1 ≤ U := by
    cases bit <;> cases first <;>
      simp [excursionCorners] at hfirst ⊢ <;> omega
  have hb := polyline_xy_bounds
    (cleanCorners (excursionCorners 31 0 (depositOffset ph) bit first false))
    (-3) 51 (if first then -15 else -1) U (by
      intro q hq
      have hm := mem_cleanCorners _ hq
      have h := excursionCorners_bounds _ _ _ _ hvlo hvhi hfirst q hm
      exact ⟨h.1,h.2.1,h.2.2.1,hc q hm⟩)
  intro q hq
  exact (hb q hq).2.2.2

theorem tailPoints_y (fromZ1 : Bool) : ∀ q ∈ tailPoints 31 0 fromZ1,
    2 ≤ q.2.1 ∧ q.2.1 ≤ 8 := by cases fromZ1 <;> decide

/-- Upper bound for a continuing source prefix, parametrized by the
scheduled deposit offset. Final keys contribute no continuing prefix. -/
theorem prefix_upper (s : DState) (U : Int) (hU : 8 ≤ U)
    (hdep : ∀ ph bit first, keyOf s = .deposit ph bit first false →
      depositOffset ph + 1 ≤ U) :
    ∀ q ∈ prefixGeom (keyOf s), q 1 ≤ U := by
  intro q hq
  unfold prefixGeom at hq
  split_ifs at hq with hcont
  · rcases List.mem_append.mp hq with hq | hq
    · have hp : ∀ r ∈ prefixPoints 31 0 (keyOf s), r.2.1 ≤ U := by
        intro r hr
        cases hk : keyOf s with
        | dormant => simp [hk,Tile.Construction.Passes.Delay.West.continuing] at hcont
        | idle ph =>
          exact le_trans (tailPoints_y false r (by simpa [hk,prefixPoints] using hr)).2 hU
        | deposit ph bit first final =>
          cases final
          · have hd := keyOf_deposit_conditions s ph bit first false hk
            have he := excursion_upper ph bit first U hd.1 hd.2.1 hd.2.2.1 hU
              (hdep ph bit first hk)
            have hr' : r ∈ excursionPoints 31 0 ph bit first false ++
                (tailPoints 31 0 true).drop 1 := by simpa [hk,prefixPoints] using hr
            rcases List.mem_append.mp hr' with hr' | hr'
            · exact he r hr'
            · exact le_trans (tailPoints_y true r (List.mem_of_mem_drop hr')).2 hU
          · simp [hk,Tile.Construction.Passes.Delay.West.continuing] at hcont
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hq
      exact hp _ (List.getElem_mem i.isLt)
    · simp only [List.mem_singleton] at hq
      subst q
      exact hU
  · simp at hq

end Tile.Construction.Passes.Delay.StageGeometry



end

-- source: Tile.Construction.Passes.Delay.StagePrefixBoundary
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.StagePrefixBoundary

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Delay.StageGeometry

open Tile.Construction.Passes.Fan.StructuralGuide

theorem polyline_head (a : RPt) (xs : List RPt) :
    a :: (polyline (a :: xs)).drop 1 = polyline (a :: xs) := by
  cases xs <;> rfl

/-- Removing adjacent duplicate corners preserves the source polyline. -/
theorem polyline_cleanAfter (a : RPt) (xs : List RPt) :
    polyline (a :: cleanAfter a xs) = polyline (a :: xs) := by
  induction xs generalizing a with
  | nil => rfl
  | cons b rest ih =>
    by_cases hab : b = a
    · subst b
      rw [cleanAfter,if_pos rfl,ih]
      simp only [polyline,axisSegment,sub_self,ne_eq,not_true_eq_false,
        Bool.false_eq_true,if_false,Int.natAbs_zero,List.range_zero,List.map_nil,
        List.nil_append]
      exact (polyline_head a rest).symm
    · rw [cleanAfter,if_neg hab]
      simp only [polyline]
      rw [ih]

theorem polyline_clean (xs : List RPt) :
    polyline (cleanCorners xs) = polyline xs := by
  cases xs with
  | nil => rfl
  | cons a rest => exact polyline_cleanAfter a rest

theorem constant_yz (a b q : RPt) (hy : a.2.1 = b.2.1) (hz : a.2.2 = b.2.2)
    (hq : q ∈ axisSegment a b) : q.2.1 = a.2.1 ∧ q.2.2 = a.2.2 := by
  by_cases hx : b.1-a.1 = 0
  · simp [axisSegment,hx,←hy,←hz] at hq
  · have hm : q ∈ (List.range (b.1-a.1).natAbs).map (fun i =>
        (a.1 + (if 0 < b.1-a.1 then 1 else -1) * ((i+1 : Nat) : Int),a.2.1,a.2.2)) := by
      simpa [axisSegment,hx] using hq
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hm
    exact ⟨rfl,rfl⟩

theorem edge_region (a b : RPt) (h : GoodEdge a b) :
    ∀ q ∈ axisSegment a b, ExcursionRegion q := by
  intro q hq
  have hx := axisSegment_x_between a b q hq
  rcases h with ⟨ha,hb,hi | he⟩
  · simp only [ExcursionRegion] at ha hb ⊢
    constructor
    · omega
    · intro hq; omega
  · have hyz := constant_yz a b q he.1 he.2 hq
    simp only [ExcursionRegion] at ha hb ⊢
    constructor
    · omega
    · intro hq
      by_cases hA : a.1 ≤ 32
      · have := ha.2 hA; omega
      · have hB : b.1 ≤ 32 := by omega
        have := hb.2 hB; omega

theorem polyline_region (xs : List RPt) (h : GoodPath xs) :
    ∀ q ∈ polyline xs, ExcursionRegion q := by
  induction xs with
  | nil => simp [polyline]
  | cons a xs ih =>
    intro q hq
    cases xs with
    | nil =>
      have he : q = a := by simpa [polyline] using hq
      subst q
      exact h
    | cons b rest =>
      simp only [polyline,List.mem_cons,List.mem_append,or_assoc] at hq
      rcases hq with rfl | hs | ht
      · exact h.1.1
      · exact edge_region a b h.1 q hs
      · exact ih h.2 q (List.mem_of_mem_drop ht)

/-- The source corners prove this invariant for every offset, including
first/final spellings. No output-phase enumeration is required. -/
theorem excursion_region (ph : Nat) (bit first final : Bool) :
    ∀ q ∈ excursionPoints 31 0 ph bit first final, ExcursionRegion q := by
  unfold excursionPoints
  rw [polyline_clean]
  apply polyline_region
  cases bit <;> cases first <;> cases final <;>
    simp [excursionCorners,GoodPath,GoodEdge,ExcursionRegion] <;> omega

theorem excursion_boundary (ph : Nat) (bit first final : Bool) :
    ∀ q ∈ excursionPoints 31 0 ph bit first final, BoundaryRegion (pointPosition q) := by
  intro q hq
  have h := excursion_region ph bit first final q hq
  simp only [ExcursionRegion] at h
  change 31 ≤ q.1 ∧ (q.1 ≤ 32 → 2 ≤ q.2.1 ∧ q.2.1 ≤ 8 ∧
    0 ≤ q.2.2 ∧ q.2.2 ≤ 5 ∧ (q.2.1 = 2 ∨ q.2.2 = 5))
  constructor
  · exact h.1
  · intro hx
    have hh := h.2 hx
    omega

theorem tail_boundary (fromZ1 : Bool) :
    ∀ q ∈ tailPoints 31 0 fromZ1, BoundaryRegion (pointPosition q) := by
  cases fromZ1 <;> decide

/-- The boundary invariant is independent of controller validity: only the
source path constructor is used. -/
theorem serial_boundary (k : DKey) :
    ∀ q ∈ serialPrefixPositions k, BoundaryRegion q := by
  have hp : ∀ r ∈ prefixPoints 31 0 k, BoundaryRegion (pointPosition r) := by
    cases k with
    | dormant => simp [prefixPoints]
    | idle ph => exact tail_boundary false
    | deposit ph bit first final =>
      cases final
      · intro r hr
        simp only [prefixPoints,Bool.false_eq_true,if_false,List.mem_append] at hr
        rcases hr with he | ht
        · exact excursion_boundary ph bit first false r he
        · exact tail_boundary true r (List.mem_of_mem_drop ht)
      · exact excursion_boundary ph bit first true
  intro q hq
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hq
  exact hp _ (List.getElem_mem i.isLt)

theorem prefix_boundary (k : DKey) : ∀ q ∈ prefixGeom k, BoundaryRegion q := by
  intro q hq
  unfold prefixGeom at hq
  split_ifs at hq
  · rcases List.mem_append.mp hq with hs | hf
    · exact serial_boundary k q hs
    · simp only [List.mem_singleton] at hf
      subst q
      decide
  · simp at hq

theorem gate_boundary (k : DKey) : ∀ q ∈ zGeom k, BoundaryRegion q := by
  intro q hq
  unfold zGeom at hq
  split_ifs at hq
  · exact serial_boundary k q hq
  · simp at hq

end Tile.Construction.Passes.Delay.StagePrefixBoundary



end

-- source: Tile.Construction.Passes.Delay.StageBoxes
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.StageBoxes

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.Positions

open Tile.Construction.Passes.Delay.StageGeometry

open Tile.Construction.Passes.Delay.SegmentGeometry

open Tile.Construction.Passes.Delay.StageNear

/-- A collision belongs to both clipped lists. -/
theorem apart_of_clip (A B : List (Position 3)) (RA RB : Rect) (m n : Int)
    (hA : Encloses RA A) (hB : Encloses RB B)
    (h : NearApart (clip RB m n A) (clip RA (-m) (-n) B) m n) :
    NearApart A B m n := by
  intro q hq r hr heq
  apply h q (List.mem_filter.mpr ⟨hq,?_⟩) r (List.mem_filter.mpr ⟨hr,?_⟩) heq
  · simp only [decide_eq_true_eq]
    rw [heq]
    exact hB r hr
  · simp only [decide_eq_true_eq]
    have hback : Position.translate (pos (32 * -m) (17 * -n) 0) r = q := by
      rw [← heq]
      funext i
      fin_cases i <;> simp [Position.translate_apply,pos] <;> ring
    rw [hback]
    exact hA q hq

theorem reader_rect (b : Bool) : Encloses stationRect (readerPositions b) := by
  unfold Encloses
  cases b <;> decide

theorem store_rect (p : Parity) (b w : Bool) :
    Encloses stationRect (nativeStorePositions p b w) := by
  unfold Encloses
  cases p <;> cases b <;> cases w <;> decide

theorem return_rect (p : Parity) (w : Bool) :
    Encloses stationRect (nativeReturnPositions p w) := by
  unfold Encloses
  cases p <;> cases w <;> decide

theorem guide_rect : Encloses stationRect guidePositions := by
  unfold Encloses
  decide

/-- The station occupies y≤20; the reset segment and head begin at y=8.
This rules out their forward-generation contact without a pair census. -/
theorem station_rect (p : Parity) (b w : Bool) :
    Encloses stationRect (stationPositions p b w) := by
  intro q hq
  simp only [stationPositions,List.mem_append,List.mem_singleton,or_assoc] at hq
  rcases hq with hr | hs | ht | hg | hf
  · exact reader_rect b q hr
  · exact store_rect p b w q hs
  · exact return_rect p w q ht
  · exact guide_rect q hg
  · subst q; decide

theorem segment_rect (first : Bool) : Encloses segmentRect (segmentPositions first) := by
  unfold Encloses
  cases first <;> decide

theorem head_rect : Encloses headRect headGeom := by
  unfold Encloses
  decide

/-- Disjoint y intervals suffice for any horizontal offset. -/
theorem apart_of_y (A B : List (Position 3)) (RA RB : Rect) (m n : Int)
    (hA : Encloses RA A) (hB : Encloses RB B) (hy : RA.yhi + 17*n < RB.ylo) :
    NearApart A B m n := by
  intro q hq r hr heq
  have ha := hA q hq
  have hb := hB r hr
  have he := congrFun heq 1
  simp only [InRect] at ha hb
  simp [Position.translate_apply,pos] at he
  omega

theorem station_next_head_apart (p : Parity) (b w : Bool) (m : Int) :
    NearApart (stationPositions p b w) headGeom m (-1) :=
  apart_of_y _ _ _ _ _ _ (station_rect p b w) head_rect (by decide)

/-- Disjoint x intervals suffice at any generation offset. -/
theorem apart_of_x (A B : List (Position 3)) (RA RB : Rect) (m n : Int)
    (hA : Encloses RA A) (hB : Encloses RB B) (hx : RB.xhi < RA.xlo + 32*m) :
    NearApart A B m n := by
  intro q hq r hr heq
  have ha := hA q hq
  have hb := hB r hr
  have he := congrFun heq 0
  simp only [InRect] at ha hb
  simp [Position.translate_apply,pos] at he
  omega

theorem reader_same_head (b : Bool) : NearApart (readerPositions b) headGeom 0 0 := by
  apply apart_of_clip _ _ stationRect headRect _ _ (reader_rect b) head_rect
  unfold NearApart
  cases b <;> decide

theorem store_same_head (p : Parity) (b w : Bool) :
    NearApart (nativeStorePositions p b w) headGeom 0 0 := by
  apply apart_of_clip _ _ stationRect headRect _ _ (store_rect p b w) head_rect
  unfold NearApart
  cases p <;> cases b <;> cases w <;> decide

theorem return_same_head (p : Parity) (w : Bool) :
    NearApart (nativeReturnPositions p w) headGeom 0 0 := by
  apply apart_of_clip _ _ stationRect headRect _ _ (return_rect p w) head_rect
  unfold NearApart
  cases p <;> cases w <;> decide

theorem guide_same_head  : NearApart (guidePositions) headGeom 0 0 := by
  apply apart_of_clip _ _ stationRect headRect _ _ (guide_rect) head_rect
  unfold NearApart
  skip <;> decide

theorem fork_same_head  : NearApart ([pos 31 1 0]) headGeom 0 0 := by
  apply apart_of_clip _ _ stationRect headRect _ _ ((by unfold Encloses; decide)) head_rect
  unfold NearApart
  skip <;> decide

/-- The reset head has index at least the station index. -/
theorem station_same_head_apart (p : Parity) (b w : Bool) (m : Int)
    (hm : m = 0 ∨ m = 1) : NearApart (stationPositions p b w) headGeom m 0 := by
  rcases hm with rfl | rfl
  · intro q hq r hr
    simp only [stationPositions,List.mem_append,List.mem_singleton,or_assoc] at hq
    rcases hq with h | h | h | h | h
    · exact reader_same_head b q h r hr
    · exact store_same_head p b w q h r hr
    · exact return_same_head p w q h r hr
    · exact guide_same_head q h r hr
    · subst q; exact fork_same_head _ (by simp) r hr
  · exact apart_of_x _ _ _ _ _ _ (station_rect p b w) head_rect (by decide)

theorem segment_next_reader (b : Bool) (first : Bool) (m : Int)
    (hm : m = -1 ∨ m = 0 ∨ m = 1) (hf : first = true → 0 ≤ m) :
    NearApart (segmentPositions first) (readerPositions b) m (-1) := by
  apply apart_of_clip _ _ segmentRect stationRect _ _ (segment_rect first) (reader_rect b)
  unfold NearApart
  rcases hm with rfl | rfl | rfl <;> cases first <;> cases b
  all_goals first | (have h := hf rfl; omega) | decide

theorem head_next_reader (b : Bool) (m : Int) (hm : m = -1 ∨ m = 0) :
    NearApart headGeom (readerPositions b) m (-1) := by
  apply apart_of_clip _ _ headRect stationRect _ _ head_rect (reader_rect b)
  unfold NearApart
  rcases hm with rfl | rfl <;> cases b <;> decide

theorem segment_next_store (p : Parity) (b w : Bool) (first : Bool) (m : Int)
    (hm : m = -1 ∨ m = 0 ∨ m = 1) (hf : first = true → 0 ≤ m) :
    NearApart (segmentPositions first) (nativeStorePositions p b w) m (-1) := by
  apply apart_of_clip _ _ segmentRect stationRect _ _ (segment_rect first) (store_rect p b w)
  unfold NearApart
  rcases hm with rfl | rfl | rfl <;> cases first <;> cases p <;> cases b <;> cases w
  all_goals first | (have h := hf rfl; omega) | decide

theorem head_next_store (p : Parity) (b w : Bool) (m : Int) (hm : m = -1 ∨ m = 0) :
    NearApart headGeom (nativeStorePositions p b w) m (-1) := by
  apply apart_of_clip _ _ headRect stationRect _ _ head_rect (store_rect p b w)
  unfold NearApart
  rcases hm with rfl | rfl <;> cases p <;> cases b <;> cases w <;> decide

theorem segment_next_return (p : Parity) (w : Bool) (first : Bool) (m : Int)
    (hm : m = -1 ∨ m = 0 ∨ m = 1) (hf : first = true → 0 ≤ m) :
    NearApart (segmentPositions first) (nativeReturnPositions p w) m (-1) := by
  apply apart_of_clip _ _ segmentRect stationRect _ _ (segment_rect first) (return_rect p w)
  unfold NearApart
  rcases hm with rfl | rfl | rfl <;> cases first <;> cases p <;> cases w
  all_goals first | (have h := hf rfl; omega) | decide

theorem head_next_return (p : Parity) (w : Bool) (m : Int) (hm : m = -1 ∨ m = 0) :
    NearApart headGeom (nativeReturnPositions p w) m (-1) := by
  apply apart_of_clip _ _ headRect stationRect _ _ head_rect (return_rect p w)
  unfold NearApart
  rcases hm with rfl | rfl <;> cases p <;> cases w <;> decide

theorem segment_next_guide  (first : Bool) (m : Int)
    (hm : m = -1 ∨ m = 0 ∨ m = 1) (hf : first = true → 0 ≤ m) :
    NearApart (segmentPositions first) (guidePositions) m (-1) := by
  apply apart_of_clip _ _ segmentRect stationRect _ _ (segment_rect first) (guide_rect)
  unfold NearApart
  rcases hm with rfl | rfl | rfl <;> cases first <;> skip
  all_goals first | (have h := hf rfl; omega) | decide

theorem head_next_guide  (m : Int) (hm : m = -1 ∨ m = 0) :
    NearApart headGeom (guidePositions) m (-1) := by
  apply apart_of_clip _ _ headRect stationRect _ _ head_rect (guide_rect)
  unfold NearApart
  rcases hm with rfl | rfl <;> skip <;> decide

theorem segment_next_fork  (first : Bool) (m : Int)
    (hm : m = -1 ∨ m = 0 ∨ m = 1) (hf : first = true → 0 ≤ m) :
    NearApart (segmentPositions first) ([pos 31 1 0]) m (-1) := by
  apply apart_of_clip _ _ segmentRect stationRect _ _ (segment_rect first)
      ((by unfold Encloses; decide))
  unfold NearApart
  rcases hm with rfl | rfl | rfl <;> cases first <;> skip
  all_goals first | (have h := hf rfl; omega) | decide

theorem head_next_fork  (m : Int) (hm : m = -1 ∨ m = 0) :
    NearApart headGeom ([pos 31 1 0]) m (-1) := by
  apply apart_of_clip _ _ headRect stationRect _ _ head_rect ((by unfold Encloses; decide))
  unfold NearApart
  rcases hm with rfl | rfl <;> skip <;> decide

/-- The first reset segment is at index zero; later segments may have
stations on either side. This is precisely the stage's index condition. -/
theorem segment_next_station_apart (p : Parity) (b w first : Bool) (m : Int)
    (hm : m = -1 ∨ m = 0 ∨ m = 1) (hf : first = true → 0 ≤ m) :
    NearApart (segmentPositions first) (stationPositions p b w) m (-1) := by
  intro q hq r hr
  simp only [stationPositions,List.mem_append,List.mem_singleton,or_assoc] at hr
  rcases hr with h | h | h | h | h
  · exact segment_next_reader b first m hm hf q hq r h
  · exact segment_next_store p b w first m hm hf q hq r h
  · exact segment_next_return p w first m hm hf q hq r h
  · exact segment_next_guide first m hm hf q hq r h
  · subst r; exact segment_next_fork first m hm hf q hq _ (by simp)

theorem head_next_station_apart (p : Parity) (b w : Bool) (m : Int)
    (hm : m = -1 ∨ m = 0) :
    NearApart headGeom (stationPositions p b w) m (-1) := by
  intro q hq r hr
  simp only [stationPositions,List.mem_append,List.mem_singleton,or_assoc] at hr
  rcases hr with h | h | h | h | h
  · exact head_next_reader b m hm q hq r h
  · exact head_next_store p b w m hm q hq r h
  · exact head_next_return p w m hm q hq r h
  · exact head_next_guide m hm q hq r h
  · subst r; exact head_next_fork m hm q hq _ (by simp)

/-- Segment generations are separated by their y intervals. -/
theorem segment_next_segment_apart (first next : Bool) (m : Int) :
    NearApart (segmentPositions first) (segmentPositions next) m (-1) :=
  apart_of_y _ _ _ _ _ _ (segment_rect first) (segment_rect next) (by decide)

theorem segment_next_head_apart (first : Bool) (m : Int) :
    NearApart (segmentPositions first) headGeom m (-1) :=
  apart_of_y _ _ _ _ _ _ (segment_rect first) head_rect (by decide)

/-- Same-generation segments do not reach west beyond the reset head. -/
theorem segment_same_head_apart (first : Bool) (m : Int) (hm : m = 0 ∨ m = 1) :
    NearApart (segmentPositions first) headGeom m 0 := by
  rcases hm with rfl | rfl
  · apply apart_of_clip _ _ segmentRect headRect _ _ (segment_rect first) head_rect
    unfold NearApart
    cases first <;> decide
  · exact apart_of_x _ _ _ _ _ _ (segment_rect first) head_rect (by decide)

/-- In a later round no segment lies west of the previous head index. -/
theorem head_next_segment_apart (first : Bool) (m : Int) (hm : m = -1 ∨ m = 0) :
    NearApart headGeom (segmentPositions first) m (-1) := by
  apply apart_of_clip _ _ headRect segmentRect _ _ head_rect (segment_rect first)
  unfold NearApart
  rcases hm with rfl | rfl <;> cases first <;> decide

theorem head_next_head_apart : NearApart headGeom headGeom 0 (-1) := by
  apply apart_of_clip _ _ headRect headRect _ _ head_rect head_rect
  unfold NearApart
  decide

end Tile.Construction.Passes.Delay.StageBoxes



end

-- source: Tile.Construction.Passes.Delay.StagePrefixNear
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.StagePrefixNear

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Delay.StructuralRoutePrefix

open Tile.Construction.Passes.Delay.StageGeometry

open Tile.Construction.Passes.Delay.StageNear

theorem idle_prefix_lower (ph : Nat) :
    ∀ q ∈ prefixGeom (.idle ph), 2 ≤ q 1 := by
  intro q hq
  simp only [prefixGeom,Tile.Construction.Passes.Delay.West.continuing,↓reduceIte] at hq
  rcases List.mem_append.mp hq with hs | hf
  · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hs
    exact (tailPoints_y false _ (List.getElem_mem i.isLt)).1
  · simp only [List.mem_singleton] at hf
    subst q
    decide

/-- Every continuing prefix is below y=19, including the first cap. -/
theorem continuing_prefix_upper (s : DState) :
    ∀ q ∈ prefixGeom (keyOf s), q 1 ≤ 18 :=
  prefix_upper s 18 (by omega) (fun ph bit first hk => by
    have h := keyOf_deposit_conditions s ph bit first false hk
    omega)

/-- Before another output phase, the prior continuing prefix is below y=9.
The small phase theorem bounds its excursion; idle tails already end at 8. -/
theorem prefix_before_output_upper (s t : DState) (ph : Nat) (bit first final : Bool)
    (ht : keyOf t = .deposit ph bit first final)
    (hphase : (keyOf t).phase = ((keyOf s).phase + 1) % 32) :
    ∀ q ∈ prefixGeom (keyOf s), q 1 ≤ 8 := by
  apply prefix_upper s 8 (by omega)
  intro a b f hs
  obtain ⟨ha,hoa⟩ := keyOf_deposit_phase s a b f false hs
  obtain ⟨hb,hob⟩ := keyOf_deposit_phase t ph bit first final ht
  have he : ph = (a + 1) % 32 := by simpa [ht,hs,DKey.phase] using hphase
  have hon : outputPhase ⟨(a + 1) % 32,Nat.mod_lt _ (by omega)⟩ = true := by
    subst ph
    exact hob
  have h := consecutive_output_offset ⟨a,ha⟩ hoa hon
  change depositOffset a ≤ 2 at h
  omega

/-- Consecutive source keys have disjoint continuing prefixes, and the same
argument separates the prior prefix from a final gate route. The later prefix
has no first-pass cap, as supplied by the stage's pass index. -/
theorem consecutive_prefix_apart (s t : DState)
    (hnfirst : (keyOf t).first = false)
    (hphase : (keyOf t).phase = ((keyOf s).phase + 1) % 32) :
    NearApart (prefixGeom (keyOf s))
      (prefixGeom (keyOf t) ++ zGeom (keyOf t)) 0 (-1) := by
  intro q hq r hr heq
  have hy := congrFun heq 1
  simp [Position.translate_apply,pos] at hy
  cases ht : keyOf t with
  | dormant => simp [ht,prefixGeom,zGeom,DKey.final,Tile.Construction.Passes.Delay.West.continuing]
                  at hr
  | idle ph =>
    have hr' : r ∈ prefixGeom (.idle ph) := by
      simpa [ht,zGeom,DKey.final] using hr
    have hlo := idle_prefix_lower ph r hr'
    have hhi := continuing_prefix_upper s q hq
    omega
  | deposit ph bit first final =>
    have hhi := prefix_before_output_upper s t ph bit first final ht hphase q hq
    have hlo : -1 ≤ r 1 := by
      rcases List.mem_append.mp hr with hp | hz
      · have h := prefix_bound t r hp
        simpa [hnfirst] using h.2.2.1
      · exact (gate_bound t r hz).2.2.1
    omega

end Tile.Construction.Passes.Delay.StagePrefixNear



end

-- source: Tile.Construction.Passes.Delay.StagePrefixContacts
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.StagePrefixContacts

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.Positions

open Tile.Construction.Passes.Delay.StageGeometry

open Tile.Construction.Passes.Delay.SegmentGeometry

open Tile.Construction.Passes.Delay.StageNear

open Tile.Construction.Passes.Delay.StageBoxes

open Tile.Construction.Passes.Delay.StagePrefixBoundary

theorem apart_of_boundary (A B : List (Position 3)) (m n : Int)
    (hA : ∀ q ∈ A, BoundaryRegion q)
    (hB : ∀ r ∈ B, ¬BoundaryRegion (Position.translate (pos (-32*m) (-17*n) 0) r)) :
    NearApart A B m n := by
  intro q hq r hr heq
  apply hB r hr
  have hback : Position.translate (pos (-32*m) (-17*n) 0) r = q := by
    rw [← heq]
    funext i
    fin_cases i <;> simp [Position.translate_apply,pos] <;> ring
  rw [hback]
  exact hA q hq

theorem reader_outside_boundary (b : Bool) (m n : Int)
    (hm : m = 0 ∨ m = 1) (hn : n = -1 ∨ n = 0 ∨ n = 1) :
    ∀ r ∈ (readerPositions b), ¬BoundaryRegion (Position.translate (pos (-32*m) (-17*n) 0) r) := by
  rcases hm with rfl | rfl <;> rcases hn with rfl | rfl | rfl <;> cases b <;> decide

theorem store_outside_boundary (p : Parity) (b w : Bool) (m n : Int)
    (hm : m = 0 ∨ m = 1) (hn : n = -1 ∨ n = 0 ∨ n = 1) :
    ∀ r ∈ (nativeStorePositions p b w), ¬BoundaryRegion
        (Position.translate (pos (-32*m) (-17*n) 0) r) := by
  rcases hm with rfl | rfl <;> rcases hn with
                                  rfl | rfl | rfl <;> cases p <;> cases b <;> cases w <;> decide

theorem return_outside_boundary (p : Parity) (w : Bool) (m n : Int)
    (hm : m = 0 ∨ m = 1) (hn : n = -1 ∨ n = 0 ∨ n = 1) :
    ∀ r ∈ (nativeReturnPositions p w), ¬BoundaryRegion
        (Position.translate (pos (-32*m) (-17*n) 0) r) := by
  rcases hm with rfl | rfl <;> rcases hn with rfl | rfl | rfl <;> cases p <;> cases w <;> decide

theorem guide_outside_boundary  (m n : Int)
    (hm : m = 0 ∨ m = 1) (hn : n = -1 ∨ n = 0 ∨ n = 1) :
    ∀ r ∈ (guidePositions), ¬BoundaryRegion (Position.translate (pos (-32*m) (-17*n) 0) r) := by
  rcases hm with rfl | rfl <;> rcases hn with rfl | rfl | rfl <;> skip <;> decide

theorem fork_outside_boundary  (m n : Int)
    (hm : m = 0 ∨ m = 1) (hn : n = -1 ∨ n = 0 ∨ n = 1) :
    ∀ r ∈ ([pos 31 1 0]), ¬BoundaryRegion (Position.translate (pos (-32*m) (-17*n) 0) r) := by
  rcases hm with rfl | rfl <;> rcases hn with rfl | rfl | rfl <;> skip <;> decide

/-- A serial source piece is east of every station. Its boundary strip
misses the station guide and fork in all neighboring generations. -/
theorem boundary_station_apart (A : List (Position 3))
    (hA : ∀ q ∈ A, BoundaryRegion q) (p : Parity) (b w : Bool) (m n : Int)
    (hm : m = 0 ∨ m = 1) (hn : n = -1 ∨ n = 0 ∨ n = 1) :
    NearApart A (stationPositions p b w) m n := by
  apply apart_of_boundary A _ m n hA
  intro r hr
  simp only [stationPositions,List.mem_append,or_assoc] at hr
  rcases hr with h | h | h | h | h
  · exact reader_outside_boundary b m n hm hn r h
  · exact store_outside_boundary p b w m n hm hn r h
  · exact return_outside_boundary p w m n hm hn r h
  · exact guide_outside_boundary m n hm hn r h
  · exact fork_outside_boundary m n hm hn r h

/-- Only a first segment can occupy column zero below a serial piece.
The middle-segment marker is therefore excluded at this particular offset. -/
theorem boundary_segment_apart (A : List (Position 3))
    (hA : ∀ q ∈ A, BoundaryRegion q) (first : Bool) (m n : Int)
    (hm : m = 0 ∨ m = 1) (hn : n = -1 ∨ n = 0 ∨ n = 1)
    (hfirst : m = 0 → n = 1 → first = true) :
    NearApart A (segmentPositions first) m n := by
  apply apart_of_boundary A _ m n hA
  rcases hm with rfl | rfl <;> rcases hn with rfl | rfl | rfl <;> cases first
  all_goals first | (have h := hfirst rfl rfl; cases h; done) | decide

/-- Heads are entirely west of the source serial boundary. -/
theorem boundary_head_apart (A : List (Position 3))
    (hA : ∀ q ∈ A, BoundaryRegion q) (m n : Int) (hm : 0 ≤ m) :
    NearApart A headGeom m n := by
  apply apart_of_boundary A _ m n hA
  intro r hr hreg
  have h := head_rect r hr
  have hx := hreg.1
  have hrx : r 0 ≤ 1 := h.2.1
  simp [Position.translate_apply,pos] at hx
  omega

end Tile.Construction.Passes.Delay.StagePrefixContacts



end

-- source: Tile.Construction.Passes.Delay.Stage
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.Stage

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Driver

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.StageGeometry

open Tile.Construction.Passes.Delay.StagePrefixNear

open Tile.Construction.Passes.Delay.StagePrefixContacts

open Tile.Construction.Passes.Delay.StagePrefixBoundary

open Tile.Construction.Passes.Delay.StageBoxes

open Tile.Construction.Passes.Delay.StageNear

open Tile.Construction.Passes.Delay.SegmentGeometry

open Tile.Construction.Passes.Delay.Delay Tile.Construction.Passes.Delay.RouteForcing

open Tile.Construction.Passes.Delay.Word (run passStart stageRow passKey isOutPhase)

/-- The cells of a pattern placed at `x`-index `k` in generation `g`. -/
theorem translate_eq_iff (a b c d : ℤ) (q q' : Position 3) :
    Position.translate (ofs a b) q = Position.translate (ofs c d) q' ↔
      Position.translate (ofs (a - c) (b - d)) q = q' := by
  constructor
  · intro h
    funext i
    have := congrFun h i
    fin_cases i <;> simp [Position.translate_apply, pos] at this ⊢ <;> linarith
  · intro h
    subst h
    funext i
    fin_cases i <;> simp [Position.translate_apply, pos] <;> ring

/-- A source-relative separation certificate gives separation after placement. -/
theorem inst_apart {CA CB : List (Position 3)} (kA gA kB gB : ℕ)
    (h : NearApart CA CB ((kB : ℤ) - kA) ((gA : ℤ) - gB)) :
    ∀ qA ∈ CA, ∀ qB ∈ CB, Position.translate (ofs (-32 * kA) (17 * gA)) qA ≠
      Position.translate (ofs (-32 * kB) (17 * gB)) qB := by
  intro qA hqA qB hqB heq
  apply h qA hqA qB hqB
  rw [translate_eq_iff] at heq
  convert heq using 1 <;> congr 1 <;> funext i
  all_goals fin_cases i <;> simp [pos] <;> ring

/-- Reverse a relative source separation. -/
theorem near_symm {A B : List (Position 3)} {m n : Int}
    (h : NearApart A B m n) : NearApart B A (-m) (-n) := by
  intro r hr q hq heq
  apply h q hq r hr
  rw [← heq]
  funext i
  fin_cases i <;> simp [Position.translate_apply,pos] <;> ring

/-- **Far patterns are disjoint**: two or more pitches apart along `x`, or two
or more generations apart when the upper pattern starts at `y ≥ -1`. -/
theorem inst_far {CA CB : List (Position 3)} {yA yB : ℤ}
    (hA : Bounded yA CA) (hB : Bounded yB CB) (kA gA kB gB : ℕ)
    (hfar : kA + 2 ≤ kB ∨ kB + 2 ≤ kA ∨ (gA + 2 ≤ gB ∧ -1 ≤ yB) ∨ (gB + 2 ≤ gA ∧ -1 ≤ yA)) :
    ∀ qA ∈ CA, ∀ qB ∈ CB, Position.translate (ofs (-32 * kA) (17 * gA)) qA ≠
      Position.translate (ofs (-32 * kB) (17 * gB)) qB := by
  intro qA hqA qB hqB heq
  obtain ⟨ax1, ax2, ay1, ay2⟩ := hA qA hqA
  obtain ⟨bx1, bx2, by1, by2⟩ := hB qB hqB
  have hx := congrFun heq 0
  have hy := congrFun heq 1
  simp [Position.translate_apply, pos] at hx hy
  rcases hfar with h | h | ⟨h, hy'⟩ | ⟨h, hy'⟩
  · have : ((kA : ℤ) + 2 ≤ kB) := by exact_mod_cast h
    linarith
  · have : ((kB : ℤ) + 2 ≤ kA) := by exact_mod_cast h
    linarith
  · have : ((gA : ℤ) + 2 ≤ gB) := by exact_mod_cast h
    linarith
  · have : ((gB : ℤ) + 2 ≤ gA) := by exact_mod_cast h
    linarith

/-- Near offsets use source-family exclusions; far offsets use rectangles. -/
theorem pattern_apart {CA CB : List (Position 3)} {yA yB : ℤ}
    (bA : Bounded yA CA) (bB : Bounded yB CB) (kA gA kB gB : ℕ)
    (hyA : gB + 2 ≤ gA → -1 ≤ yA) (hyB : gA + 2 ≤ gB → -1 ≤ yB)
    (hnearSource : ∀ m n : ℤ, -1 ≤ m → m ≤ 1 → -1 ≤ n → n ≤ 1 → m = (kB : ℤ) - kA →
      n = (gA : ℤ) - gB → NearApart CA CB m n) :
    ∀ qA ∈ CA, ∀ qB ∈ CB, Position.translate (ofs (-32 * kA) (17 * gA)) qA ≠
      Position.translate (ofs (-32 * kB) (17 * gB)) qB := by
  by_cases hnear : kB ≤ kA + 1 ∧ kA ≤ kB + 1 ∧ gB ≤ gA + 1 ∧ gA ≤ gB + 1
  · exact inst_apart kA gA kB gB
      (hnearSource _ _ (by omega) (by omega) (by omega) (by omega) rfl rfl)
  · apply inst_far bA bB kA gA kB gB
    by_cases h1 : kA + 2 ≤ kB
    · exact Or.inl h1
    by_cases h2 : kB + 2 ≤ kA
    · exact Or.inr (Or.inl h2)
    by_cases h3 : gA + 2 ≤ gB
    · exact Or.inr (Or.inr (Or.inl ⟨h3, hyB h3⟩))
    have h4 : gB + 2 ≤ gA := by omega
    exact Or.inr (Or.inr (Or.inr ⟨h4, hyA h4⟩))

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

theorem passKey_phase (hw : w.head? = some true) (hL : 2 ≤ w.length) (g : ℕ)
    (hg : g ≤ lastPass w) : (passKey w g).phase = g % 32 := by
  rcases passKey_cases hw hL g hg with ⟨-, hk⟩ | ⟨m, -, -, -, hk⟩ <;> rw [hk] <;> rfl

theorem passKey_first (hw : w.head? = some true) (hL : 2 ≤ w.length) (g : ℕ)
    (hg : g ≤ lastPass w) (h : (passKey w g).first = true) : g = 0 := by
  rcases passKey_cases hw hL g hg with ⟨-, hk⟩ | ⟨m, -, hgm, -, hk⟩
  · rw [hk] at h; simp [DKey.first] at h
  · rw [hk] at h
    simp only [DKey.first, decide_eq_true_eq] at h
    subst h
    simp [hgm, Tile.Construction.Passes.Delay.Transducer.phasePass]

end Keys

section Cells

variable (p0 : Parity) (w : List Bool)

end Cells

theorem pre_bound (w : List Bool) (g : Nat) :
    Bounded (if (passKey w g).first then -15 else -1) (prefixGeom (passKey w g)) :=
  prefix_bound (passState w g)

theorem z_bound (w : List Bool) (g : Nat) :
    Bounded (-1) (zGeom (passKey w g)) := gate_bound (passState w g)

theorem st_bound (p : Parity) (b bp : Bool) : Bounded (-1) (geom p b bp) :=
  station_bound p b bp

theorem segment_geom_at (i : Nat) :
    (if i = 0 then segGeomF else segGeomM) = segmentPositions (decide (i = 0)) := by
  by_cases h : i = 0 <;> simp [h]

section Apart

variable {p0 : Parity} {w : List Bool} {c : Position 3} {g g' : ℕ}

variable (hw : w.head? = some true) (hL : 2 ≤ w.length)

include hw hL

theorem pre_ylo (hg : g ≤ lastPass w) (h : 1 ≤ g) :
    (-1 : ℤ) ≤ (if (passKey w g).first then -15 else -1) := by
  cases hf : (passKey w g).first
  · simp
  · exact absurd (passKey_first hw hL g hg hf) (by omega)

theorem passKey_nonfirst (hg : g ≤ lastPass w) (h : 1 ≤ g) :
    (passKey w g).first = false := by
  cases hf : (passKey w g).first
  · rfl
  · exact absurd (passKey_first hw hL g hg hf) (by omega)

theorem apart_st_pre (hg' : g' < lastPass w) (hle : g ≤ g') (hA : StCell p0 w g c)
    (hB : PreCell w g' c) : False := by
  obtain ⟨kA,hkA,q,hq,hcA⟩ := hA
  obtain ⟨r,hr,hcB⟩ := hB
  refine pattern_apart (st_bound (par p0 g) (rowBit w g kA) (rowBit w (g+1) kA)) (pre_bound w g')
    kA g 0 g' (fun _ => le_rfl) (fun h => pre_ylo hw hL hg'.le (by omega)) ?_ q hq r hr
        (hcA.symm.trans hcB)
  intro m n hmlo hmhi hnlo hnhi hm hn
  simpa using near_symm (boundary_station_apart _ (prefix_boundary (passKey w g'))
    (par p0 g) (rowBit w g kA) (rowBit w (g+1) kA)
    (-m) (-n) (by omega) (by omega))

omit hw hL in
theorem apart_st_hd (hle : g ≤ g') (hA : StCell p0 w g c)
    (hB : HeadCell w g' c) : False := by
  obtain ⟨kA,hkA,q,hq,hcA⟩ := hA
  obtain ⟨r,hr,hcB⟩ := hB
  refine pattern_apart (st_bound (par p0 g) (rowBit w g kA) (rowBit w (g+1) kA)) head_bound
    kA g (w.length-1) g' (fun _ => le_rfl) (fun _ => le_rfl) ?_ q hq r hr (hcA.symm.trans hcB)
  intro m n hmlo hmhi hnlo hnhi hm hn
  have hn0 : n = -1 ∨ n = 0 := by omega
  rcases hn0 with rfl | rfl
  · exact station_next_head_apart _ _ _ _
  · exact station_same_head_apart _ _ _ m (by omega)

theorem apart_st_z (hg' : g' ≤ lastPass w) (hle : g ≤ g') (hA : StCell p0 w g c)
    (hB : ZCell w g' c) : False := by
  obtain ⟨kA,hkA,q,hq,hcA⟩ := hA
  obtain ⟨r,hr,hcB⟩ := hB
  refine pattern_apart (st_bound (par p0 g) (rowBit w g kA) (rowBit w (g+1) kA)) (z_bound w g')
    kA g 0 g' (fun _ => le_rfl) (fun _ => le_rfl) ?_ q hq r hr (hcA.symm.trans hcB)
  intro m n hmlo hmhi hnlo hnhi hm hn
  simpa using near_symm (boundary_station_apart _ (gate_boundary (passKey w g'))
    (par p0 g) (rowBit w g kA) (rowBit w (g+1) kA)
    (-m) (-n) (by omega) (by omega))

theorem apart_pre_st (hg : g < lastPass w) (hlt : g < g') (hA : PreCell w g c)
    (hB : StCell p0 w g' c) : False := by
  obtain ⟨q,hq,hcA⟩ := hA
  obtain ⟨kB,hkB,r,hr,hcB⟩ := hB
  refine pattern_apart (pre_bound w g) (st_bound (par p0 g') (rowBit w g' kB) (rowBit w (g'+1) kB))
    0 g kB g' (fun h => by omega) (fun _ => le_rfl) ?_ q hq r hr (hcA.symm.trans hcB)
  intro m n hmlo hmhi hnlo hnhi hm hn
  exact boundary_station_apart _ (prefix_boundary (passKey w g)) _ _ _ m n
    (by omega) (by omega)

theorem apart_pre_pre (hg' : g' < lastPass w) (hlt : g < g') (hA : PreCell w g c)
    (hB : PreCell w g' c) : False := by
  obtain ⟨q,hq,hcA⟩ := hA
  obtain ⟨r,hr,hcB⟩ := hB
  refine pattern_apart (pre_bound w g) (pre_bound w g')
    0 g 0 g' (fun h => by omega) (fun h => pre_ylo hw hL hg'.le (by omega)) ?_ q hq r hr
        (hcA.symm.trans hcB)
  intro m n hmlo hmhi hnlo hnhi hm hn
  have hm0 : m = 0 := by omega
  have hn0 : n = -1 := by omega
  have hgstep : g' = g + 1 := by omega
  rw [hm0,hn0]
  have hf : (passKey w g').first = false := passKey_nonfirst hw hL hg'.le (by omega)
  have hp : (passKey w g').phase = ((passKey w g).phase + 1) % 32 := by
    rw [passKey_phase hw hL g' hg'.le, passKey_phase hw hL g (by omega)]
    omega
  have h := consecutive_prefix_apart (passState w g) (passState w g') hf hp
  intro q hq r hr heq
  exact h q hq r (List.mem_append_left _ hr) heq

theorem apart_pre_seg (hg : g < lastPass w) (hle : g ≤ g') (hA : PreCell w g c)
    (hB : SegCell w g' c) : False := by
  obtain ⟨q,hq,hcA⟩ := hA
  obtain ⟨kB,hkB,r,hr,hcB⟩ := hB
  rw [segment_geom_at] at hr
  refine pattern_apart (pre_bound w g) (segment_bound (decide (kB = 0)))
    0 g kB g' (fun h => by omega) (fun _ => le_rfl) ?_ q hq r hr (hcA.symm.trans hcB)
  intro m n hmlo hmhi hnlo hnhi hm hn
  exact boundary_segment_apart _ (prefix_boundary (passKey w g)) _ m n
    (by omega) (by omega) (by intro hm0 hn1; omega)

theorem apart_pre_hd (hg : g < lastPass w) (hle : g ≤ g') (hA : PreCell w g c)
    (hB : HeadCell w g' c) : False := by
  obtain ⟨q,hq,hcA⟩ := hA
  obtain ⟨r,hr,hcB⟩ := hB
  refine pattern_apart (pre_bound w g) head_bound
    0 g (w.length-1) g' (fun h => by omega) (fun _ => le_rfl) ?_ q hq r hr (hcA.symm.trans hcB)
  intro m n hmlo hmhi hnlo hnhi hm hn
  exact boundary_head_apart _ (prefix_boundary (passKey w g)) m n (by omega)

theorem apart_pre_z (hg : g < lastPass w) (hg' : g' = lastPass w) (hle : g ≤ g')
    (hA : PreCell w g c)
    (hB : ZCell w g' c) : False := by
  obtain ⟨q,hq,hcA⟩ := hA
  obtain ⟨r,hr,hcB⟩ := hB
  refine pattern_apart (pre_bound w g) (z_bound w g')
    0 g 0 g' (fun h => by omega) (fun _ => le_rfl) ?_ q hq r hr (hcA.symm.trans hcB)
  intro m n hmlo hmhi hnlo hnhi hm hn
  have hm0 : m = 0 := by omega
  have hn0 : n = -1 := by omega
  have hgstep : g' = g + 1 := by omega
  rw [hm0,hn0]
  have hf : (passKey w g').first = false := passKey_nonfirst hw hL hg'.le (by omega)
  have hp : (passKey w g').phase = ((passKey w g).phase + 1) % 32 := by
    rw [passKey_phase hw hL g' hg'.le, passKey_phase hw hL g (by omega)]
    omega
  have h := consecutive_prefix_apart (passState w g) (passState w g') hf hp
  intro q hq r hr heq
  exact h q hq r (List.mem_append_right _ hr) heq

omit hw hL in
theorem apart_seg_st (hlt : g < g') (hA : SegCell w g c)
    (hB : StCell p0 w g' c) : False := by
  obtain ⟨kA,hkA,q,hq,hcA⟩ := hA
  rw [segment_geom_at] at hq
  obtain ⟨kB,hkB,r,hr,hcB⟩ := hB
  refine pattern_apart (segment_bound (decide (kA = 0)))
      (st_bound (par p0 g') (rowBit w g' kB) (rowBit w (g'+1) kB))
    kA g kB g' (fun _ => le_rfl) (fun _ => le_rfl) ?_ q hq r hr (hcA.symm.trans hcB)
  intro m n hmlo hmhi hnlo hnhi hm hn
  have hn0 : n = -1 := by omega
  rw [hn0]
  exact segment_next_station_apart (par p0 g') (rowBit w g' kB)
    (rowBit w (g'+1) kB) (decide (kA = 0)) m (by omega) (by
    intro hi
    have hi0 : kA = 0 := by simpa only [decide_eq_true_eq] using hi
    omega)

theorem apart_seg_pre (hg' : g' < lastPass w) (hlt : g < g') (hA : SegCell w g c)
    (hB : PreCell w g' c) : False := by
  obtain ⟨kA,hkA,q,hq,hcA⟩ := hA
  rw [segment_geom_at] at hq
  obtain ⟨r,hr,hcB⟩ := hB
  refine pattern_apart (segment_bound (decide (kA = 0))) (pre_bound w g')
    kA g 0 g' (fun _ => le_rfl) (fun h => pre_ylo hw hL hg'.le (by omega)) ?_ q hq r hr
        (hcA.symm.trans hcB)
  intro m n hmlo hmhi hnlo hnhi hm hn
  simpa using near_symm (boundary_segment_apart _ (prefix_boundary (passKey w g'))
    (decide (kA = 0)) (-m) (-n) (by omega) (by omega) (by
      intro hm0 hn1
      have hi0 : kA = 0 := by omega
      simp [hi0]))

omit hw hL in
theorem apart_seg_seg (hlt : g < g') (hA : SegCell w g c)
    (hB : SegCell w g' c) : False := by
  obtain ⟨kA,hkA,q,hq,hcA⟩ := hA
  rw [segment_geom_at] at hq
  obtain ⟨kB,hkB,r,hr,hcB⟩ := hB
  rw [segment_geom_at] at hr
  refine pattern_apart (segment_bound (decide (kA = 0))) (segment_bound (decide (kB = 0)))
    kA g kB g' (fun _ => le_rfl) (fun _ => le_rfl) ?_ q hq r hr (hcA.symm.trans hcB)
  intro m n hmlo hmhi hnlo hnhi hm hn
  have hn0 : n = -1 := by omega
  rw [hn0]
  exact segment_next_segment_apart _ _ _

omit hw hL in
theorem apart_seg_hd (hle : g ≤ g') (hA : SegCell w g c)
    (hB : HeadCell w g' c) : False := by
  obtain ⟨kA,hkA,q,hq,hcA⟩ := hA
  rw [segment_geom_at] at hq
  obtain ⟨r,hr,hcB⟩ := hB
  refine pattern_apart (segment_bound (decide (kA = 0))) head_bound
    kA g (w.length-1) g' (fun _ => le_rfl) (fun _ => le_rfl) ?_ q hq r hr (hcA.symm.trans hcB)
  intro m n hmlo hmhi hnlo hnhi hm hn
  have hn0 : n = -1 ∨ n = 0 := by omega
  rcases hn0 with rfl | rfl
  · exact segment_next_head_apart _ _
  · exact segment_same_head_apart _ m (by omega)

theorem apart_seg_z (hg' : g' ≤ lastPass w) (hle : g ≤ g') (hA : SegCell w g c)
    (hB : ZCell w g' c) : False := by
  obtain ⟨kA,hkA,q,hq,hcA⟩ := hA
  rw [segment_geom_at] at hq
  obtain ⟨r,hr,hcB⟩ := hB
  refine pattern_apart (segment_bound (decide (kA = 0))) (z_bound w g')
    kA g 0 g' (fun _ => le_rfl) (fun _ => le_rfl) ?_ q hq r hr (hcA.symm.trans hcB)
  intro m n hmlo hmhi hnlo hnhi hm hn
  simpa using near_symm (boundary_segment_apart _ (gate_boundary (passKey w g'))
    (decide (kA = 0)) (-m) (-n) (by omega) (by omega) (by
      intro hm0 hn1
      have hi0 : kA = 0 := by omega
      simp [hi0]))

omit hw hL in
theorem apart_hd_st (hlt : g < g') (hA : HeadCell w g c)
    (hB : StCell p0 w g' c) : False := by
  obtain ⟨q,hq,hcA⟩ := hA
  obtain ⟨kB,hkB,r,hr,hcB⟩ := hB
  refine pattern_apart head_bound (st_bound (par p0 g') (rowBit w g' kB) (rowBit w (g'+1) kB))
    (w.length-1) g kB g' (fun _ => le_rfl) (fun _ => le_rfl) ?_ q hq r hr (hcA.symm.trans hcB)
  intro m n hmlo hmhi hnlo hnhi hm hn
  have hn0 : n = -1 := by omega
  rw [hn0]
  exact head_next_station_apart _ _ _ m (by omega)

theorem apart_hd_pre (hg' : g' < lastPass w) (hlt : g < g') (hA : HeadCell w g c)
    (hB : PreCell w g' c) : False := by
  obtain ⟨q,hq,hcA⟩ := hA
  obtain ⟨r,hr,hcB⟩ := hB
  refine pattern_apart head_bound (pre_bound w g')
    (w.length-1) g 0 g' (fun _ => le_rfl) (fun h => pre_ylo hw hL hg'.le (by omega)) ?_ q hq r hr
        (hcA.symm.trans hcB)
  intro m n hmlo hmhi hnlo hnhi hm hn
  simpa using near_symm (boundary_head_apart _ (prefix_boundary (passKey w g'))
    (-m) (-n) (by omega))

omit hw hL in
theorem apart_hd_seg (hlt : g < g') (hA : HeadCell w g c)
    (hB : SegCell w g' c) : False := by
  obtain ⟨q,hq,hcA⟩ := hA
  obtain ⟨kB,hkB,r,hr,hcB⟩ := hB
  rw [segment_geom_at] at hr
  refine pattern_apart head_bound (segment_bound (decide (kB = 0)))
    (w.length-1) g kB g' (fun _ => le_rfl) (fun _ => le_rfl) ?_ q hq r hr (hcA.symm.trans hcB)
  intro m n hmlo hmhi hnlo hnhi hm hn
  have hn0 : n = -1 := by omega
  rw [hn0]
  exact head_next_segment_apart _ m (by omega)

omit hw hL in
theorem apart_hd_hd (hlt : g < g') (hA : HeadCell w g c)
    (hB : HeadCell w g' c) : False := by
  obtain ⟨q,hq,hcA⟩ := hA
  obtain ⟨r,hr,hcB⟩ := hB
  refine pattern_apart head_bound head_bound
    (w.length-1) g (w.length-1) g' (fun _ => le_rfl) (fun _ => le_rfl) ?_ q hq r hr
        (hcA.symm.trans hcB)
  intro m n hmlo hmhi hnlo hnhi hm hn
  have hm0 : m = 0 := by omega
  have hn0 : n = -1 := by omega
  rw [hm0,hn0]
  exact head_next_head_apart

theorem apart_hd_z (hg' : g' ≤ lastPass w) (hle : g ≤ g') (hA : HeadCell w g c)
    (hB : ZCell w g' c) : False := by
  obtain ⟨q,hq,hcA⟩ := hA
  obtain ⟨r,hr,hcB⟩ := hB
  refine pattern_apart head_bound (z_bound w g')
    (w.length-1) g 0 g' (fun _ => le_rfl) (fun _ => le_rfl) ?_ q hq r hr (hcA.symm.trans hcB)
  intro m n hmlo hmhi hnlo hnhi hm hn
  simpa using near_symm (boundary_head_apart _ (gate_boundary (passKey w g'))
    (-m) (-n) (by omega))

/-- **Rounds are disjoint**: no cell belongs to two rounds of a stage. -/
theorem round_apart (hlt : g < g') (hg' : g' ≤ lastPass w) (hA : RoundCell p0 w g c)
    (hB : RoundCell p0 w g' c) : False := by
  rcases hA with hA | ⟨hgA, hA | hA | hA⟩ | ⟨hgA, -⟩
  · rcases hB with hB | ⟨hgB, hB | hB | hB⟩ | ⟨hgB, hB⟩
    · exact apart_st_st hlt hA hB
    · exact apart_st_pre hw hL hgB hlt.le hA hB
    · exact apart_st_seg hlt.le hA hB
    · exact apart_st_hd hlt.le hA hB
    · exact apart_st_z hw hL hg' hlt.le hA hB
  · rcases hB with hB | ⟨hgB, hB | hB | hB⟩ | ⟨hgB, hB⟩
    · exact apart_pre_st hw hL hgA hlt hA hB
    · exact apart_pre_pre hw hL hgB hlt hA hB
    · exact apart_pre_seg hw hL hgA hlt.le hA hB
    · exact apart_pre_hd hw hL hgA hlt.le hA hB
    · exact apart_pre_z hw hL hgA hgB hlt.le hA hB
  · rcases hB with hB | ⟨hgB, hB | hB | hB⟩ | ⟨hgB, hB⟩
    · exact apart_seg_st hlt hA hB
    · exact apart_seg_pre hw hL hgB hlt hA hB
    · exact apart_seg_seg hlt hA hB
    · exact apart_seg_hd hlt.le hA hB
    · exact apart_seg_z hw hL hg' hlt.le hA hB
  · rcases hB with hB | ⟨hgB, hB | hB | hB⟩ | ⟨hgB, hB⟩
    · exact apart_hd_st hlt hA hB
    · exact apart_hd_pre hw hL hgB hlt hA hB
    · exact apart_hd_seg hlt hA hB
    · exact apart_hd_hd hlt hA hB
    · exact apart_hd_z hw hL hg' hlt.le hA hB
  · omega

end Apart

end Tile.Construction.Passes.Delay.Stage



end

-- source: Tile.Construction.Return.CdCoherence
section

open Tile.Construction.Return.RetNativeJ (rotP rotD retFrame claimPos)

set_option autoImplicit false

namespace Tile.Construction.Return.CdCoherence

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Return.CdNativeJ

open Tile.Construction.Passes.Out.BtermLiftJ (Pt P)

open Tile.Construction.Model.Witness (R5CodeData)

open Tile.Construction.Native.QT (rhoPow)

open Tile.ATAM.R5Service (Macro)

/-- Station origins of the SELECT row: `origin j = (-32 j, 0, 0)`. -/
theorem origin_eq (Dt : Tile.Construction.Select.Select.Data) :
    ∀ j : ℕ, Dt.driver.origin j = ![-(32 * (j : ℤ)), 0, 0]
  | 0 => by
    funext i; fin_cases i <;> rfl
  | j + 1 => by
    show Position.translate (Tile.Construction.Select.Select.pos (-32) 0 0) (Dt.driver.origin j) = _
    rw [origin_eq Dt j]
    funext i
    fin_cases i <;> simp [Position.translate, Tile.Construction.Select.Select.pos] <;> ring

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  (D : R5CodeData Tile.Construction.Platform.TileNumbering.platform
      Tile.Construction.Platform.TileNumbering.tileIndex code
    hcode)

section Spelling

open Tile.Construction.Labels.CDprime

open Tile.Construction.Return.Generated (inventoryTileAt cprimeIn)

end Spelling

end Tile.Construction.Return.CdCoherence



end

-- source: Tile.Construction.Passes.Out.OutgoingSource
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Out.OutgoingSource

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

/-- Choice and deterministic sources use the same suffix-indexed pitch.
Only the origin recursion and the literal source shifts are unfolded. -/
theorem cbp_driver_origin_eq (side : Fin 4) (odd : Bool) (n : Nat) :
    (cbpData side odd).driver.origin n =
      (Tile.Construction.Passes.Delay.Driver.driver .D .even).origin n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      change Position.translate (pos (-32) 0 0) ((cbpData side odd).driver.origin n) =
        Position.translate (pos (-32) 0 0)
            ((Tile.Construction.Passes.Delay.Driver.driver .D .even).origin n)
      exact congrArg (Position.translate (pos (-32) 0 0)) ih

theorem cbpStationOrigin_eq (side : Fin 4) (odd : Bool) (length column : Nat) :
    cbpStationOrigin side odd length column = columnOrigin length column := by
  simp only [cbpStationOrigin,columnOrigin,stationOrigin,cbp_driver_origin_eq]

end Tile.Construction.Passes.Out.OutgoingSource

namespace Tile.Construction.Passes.Out.OutgoingSource.Dispatch

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

end Tile.Construction.Passes.Out.OutgoingSource.Dispatch

namespace Tile.Construction.Passes.Out.OutgoingSource

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

end Tile.Construction.Passes.Out.OutgoingSource

namespace Tile.Construction.Passes.Out.OutgoingSource.StaticF

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.E
  Tile.Construction.Passes.Delay.DepositRepairStock.N
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

end Tile.Construction.Passes.Out.OutgoingSource.StaticF

namespace Tile.Construction.Passes.Out.OutgoingSource

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

end Tile.Construction.Passes.Out.OutgoingSource

namespace Tile.Construction.Passes.Out.OutgoingSource.StaticReturn

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory

end Tile.Construction.Passes.Out.OutgoingSource.StaticReturn

namespace Tile.Construction.Passes.Out.OutgoingSource

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

end Tile.Construction.Passes.Out.OutgoingSource

namespace Tile.Construction.Passes.Out.OutgoingSource.StaticOrigin

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory

end Tile.Construction.Passes.Out.OutgoingSource.StaticOrigin

namespace Tile.Construction.Passes.Out.OutgoingSource

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

end Tile.Construction.Passes.Out.OutgoingSource

namespace Tile.Construction.Passes.Out.OutgoingSource.PaperStatic

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

open Tile.Simulation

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

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

end Tile.Construction.Passes.Out.OutgoingSource.PaperStatic



end

-- source: Tile.Construction.Passes.Delay.Generation
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.Generation

open Tile.Construction.Passes.Out.OutgoingSource

/-- The outgoing source evaluator on the DELAY control is the DELAY word run. -/
theorem bitRun_delay_eq : ∀ (s : Tile.Construction.Passes.Delay.Control.DState) (w : List Bool),
    bitRun Tile.Construction.Passes.Delay.Control.delta s w =
        Tile.Construction.Passes.Delay.Word.run s w
  | _, [] => rfl
  | s, b :: w => by
    simp only [bitRun, Tile.Construction.Passes.Delay.Word.run, bitRun_delay_eq _ w]

/-- A DELAY run's key is the stage key of its original word and generation. -/
theorem run_key_eq (run : DelayRun) :
    run.key = Tile.Construction.Passes.Delay.Word.passKey run.original.bits run.generation := by
  unfold DelayRun.key DelayRun.finalState Tile.Construction.Passes.Delay.Word.passKey
  simp only [Engine.finalState, Engine.delta, Engine.initial, DelayRun.word, DelayRun.initial]
  exact congrArg (fun x => Tile.Construction.Passes.Delay.Control.keyOf x.2) (bitRun_delay_eq _ _)

/-- At the last generation the key is the final deposit. -/
theorem key_last (run : DelayRun) (hw : Stoppable run.original.bits)
    (hg : run.generation = lastGeneration run.original.bits) :
    run.key = .deposit (lastGeneration run.original.bits % 32) true false true := by
  rw [run_key_eq, hg]
  exact (Tile.Construction.Passes.Delay.Word.stage_stop _ hw.1 hw.2).2

/-- An idle key is not the last generation. -/
theorem lt_of_idle (run : DelayRun) (hw : Stoppable run.original.bits)
    (hg : run.generation ≤ lastGeneration run.original.bits) {phase : ℕ}
    (hk : run.key = .idle phase) : run.generation < lastGeneration run.original.bits := by
  rcases Nat.lt_or_eq_of_le hg with h | h
  · exact h
  · rw [key_last run hw h] at hk
    cases hk

/-- A continuing key is not the last generation. -/
theorem lt_of_continuing (run : DelayRun) (hw : Stoppable run.original.bits)
    (hg : run.generation ≤ lastGeneration run.original.bits)
    (hk : Tile.Construction.Passes.Delay.West.continuing run.key = true) :
    run.generation < lastGeneration run.original.bits := by
  rcases Nat.lt_or_eq_of_le hg with h | h
  · exact h
  · rw [key_last run hw h] at hk
    cases hk

end Tile.Construction.Passes.Delay.Generation



end

-- source: Tile.Construction.Tower.PredSeams
section

set_option autoImplicit false

namespace Tile.Construction.Tower.PredSeams

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Out.OutgoingSource

open Tile.Checker.TreeStock (pos)

noncomputable section

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

theorem frame_shift_place (f : NativeFrame) (a b : Position 3) :
    (f.shift a).place b = f.place (a + b) := by
  simp only [NativeFrame.shift, NativeFrame.place, Position.translate,
    QuarterTurn.rotatePosition_add]
  abel

end

end Tile.Construction.Tower.PredSeams



end

-- source: Tile.Construction.Take.Address
section

set_option autoImplicit false

namespace Tile.Construction.Take.Address

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Encoding.SideEncoder (bindingSet)

open Tile.Construction.Native.QT (rhoPow)

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

/-- The station origin of column `col` of a CBP row is `(32 col, 0, 0)`. -/
theorem cbpStationOrigin_eq (side : Fin 4) (odd : Bool) (len col : Nat) (h : col < len) :
    Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin side odd len col =
        ![32 * (col : ℤ), 0, 0] := by
  unfold Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin
  dsimp only
  rw [Tile.Construction.Return.CdCoherence.origin_eq,
      Tile.Construction.Return.CdCoherence.origin_eq]
  funext i
  fin_cases i <;> simp [Position.translate] <;> omega

variable {code : CanonicalTargetCode 2} (hcode : code.Valid) (hseed : code.seed.length = 1)

end Tile.Construction.Take.Address



end

-- source: Tile.Construction.Dispatch.Cube
section

set_option autoImplicit false

noncomputable section

namespace Tile.Construction.Dispatch.Cube

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame cbpData)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root SourcePiece)

open Tile.Construction.Dispatch.Anchor (AnchoredRoot)

open Tile.Construction.Passes.Out.CarriedWord (Content Marks render recsFrom recSyms segsOf segSyms flagSyms cbSyms preSyms postSyms Sym)

open Tile.Construction.Select.SiteIndex (bits bits_cons bits_append)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator

section Lengths

theorem six_le_recsFrom (c : Content) (mk : Marks) : ∀ (r k : ℕ),
    6 * k ≤ (bits (recsFrom c mk r k)).length
  | _, 0 => by simp [recsFrom]
  | r, k + 1 => by
    have ih := six_le_recsFrom c mk (r + 1) k
    have h6 : (bits [Sym.B (decide (mk.bstar = some r)) (decide (mk.bdag = some r))]).length = 6 :=
      rfl
    simp only [recsFrom, recSyms, bits_append, bits_cons, List.length_append] at ih ⊢
    have : (Tile.Construction.Select.Select.encF
        (Sym.B (decide (mk.bstar = some r)) (decide (mk.bdag = some r)))).length = 6 := rfl
    omega

theorem six_n_le_render (c : Content) (mk : Marks) : 6 * c.n ≤ (bits (render c mk)).length := by
  have h := six_le_recsFrom c mk 1 c.n
  simp only [render, bits_append, bits_cons, List.length_append]
  omega

end Lengths

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

theorem columnOrigin_coords (len c : ℕ) (hc : c < len) :
    Tile.Construction.Passes.Out.OutgoingSource.columnOrigin len c = ![32 * (c : ℤ), 0, 0] := by
  rw [← Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin_eq 0 false,
    Tile.Construction.Take.Address.cbpStationOrigin_eq _ _ _ _ hc]

section CBP

variable {root : Root} (h : AnchoredRoot code hcode hseed root)
  (phase : Fin (root.content.n+1))

include h

end CBP

section FUP

variable {root : Root} (h : AnchoredRoot code hcode hseed root) (pass : Fin 9)

include h

end FUP

open Tile.Checker.FiniteSingletonTrace (PhysicalMove)

open Tile.Construction.Passes.Fan.Route (segmentPiece lowerCorners lowerPoints routeColumn point tailPoints tailPiece serialPiece headPoints)

section FAN

variable {root : Root} (h : AnchoredRoot code hcode hseed root)

include h

end FAN

end Tile.Construction.Dispatch.Cube



end

end

-- source: Tile.Construction.Passes.Delay.Cube
section

set_option autoImplicit false

noncomputable section

namespace Tile.Construction.Passes.Delay.Cube

open Tile.ATAM Tile.Geometry Tile.Blocks

open Tile.Construction.Chain.RetentionHome (vec place Leg Lz hz)

open Tile.Construction.Model.Scale (Pt)

open Tile.Construction.Chain.RetentionCommit (InCube)

section Routes

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Out.OutgoingFrames (ptOf)

end Routes

section Pieces

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Out.OutgoingFrames (ptOf)

open Tile.Construction.Passes.Out.OutgoingSource (SourcePiece DelayRun)

/-- A continuing route splits into its prefix and the rest. -/
theorem mem_continuing (μ : Mode) (p : Parity) (k : DKey) (L : ℕ)
    {m : Position 3 × Tile.Checker.FiniteSingletonTrace.PhysicalTile 3
        Tile.Construction.Passes.Delay.Core.Label}
    (hm : m ∈ Tile.Construction.Passes.Delay.StructuralRouteContinuation.continuingPiece μ p k 0 0
        L) :
    m ∈ Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixPiece μ p k
        (0 - 1 + 32 * (L : ℤ)) 0 ∨
      m ∈ [(Tile.Checker.TreeStock.pos (0 - 1 + 32 * (L : ℤ)) (0 + 8) 5,
        Tile.Construction.Passes.Delay.StructuralRouteContinuation.tailForkTile μ p k)] ++
      ((List.range L).reverse.flatMap fun i =>
        Tile.Construction.Passes.Delay.StructuralRouteContinuation.segmentPiece μ p k
            (decide (i + 1 = L))
          (0 - 1 + 32 * ((i + 1 : ℕ) : ℤ)) 0) ++
      Tile.Construction.Passes.Delay.StructuralRouteContinuation.headPiece μ p k
        (Tile.Construction.Passes.Delay.StructuralRouteContinuation.nextLaunch μ p k) (0 - 1)
            0 := by
  unfold Tile.Construction.Passes.Delay.StructuralRouteContinuation.continuingPiece at hm
  simp only [List.mem_append] at hm ⊢
  tauto

/-- The continuing route without its prefix (`delayTail`'s moves). -/
theorem drop_continuing (μ : Mode) (p : Parity) (k : DKey) (L : ℕ) :
    (Tile.Construction.Passes.Delay.StructuralRouteContinuation.continuingPiece μ p k 0 0 L).drop
        (Tile.Construction.Passes.Delay.StructuralRouteGeometry.prefixPoints (32 * (L : ℤ) - 1) 0
            k).length =
      [(Tile.Checker.TreeStock.pos (0 - 1 + 32 * (L : ℤ)) (0 + 8) 5,
        Tile.Construction.Passes.Delay.StructuralRouteContinuation.tailForkTile μ p k)] ++
      ((List.range L).reverse.flatMap fun i =>
        Tile.Construction.Passes.Delay.StructuralRouteContinuation.segmentPiece μ p k
            (decide (i + 1 = L))
          (0 - 1 + 32 * ((i + 1 : ℕ) : ℤ)) 0) ++
      Tile.Construction.Passes.Delay.StructuralRouteContinuation.headPiece μ p k
        (Tile.Construction.Passes.Delay.StructuralRouteContinuation.nextLaunch μ p k) (0 - 1)
            0 := by
  have hx : (32 * (L : ℤ) - 1) = 0 - 1 + 32 * (L : ℤ) := by ring
  unfold Tile.Construction.Passes.Delay.StructuralRouteContinuation.continuingPiece
  rw [hx, List.append_assoc, List.append_assoc, List.append_assoc]
  apply List.drop_left'
  simp [Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixPiece]

end Pieces

end Tile.Construction.Passes.Delay.Cube



end

end

-- source: Tile.Construction.Passes.Out.OutgoingEnvelope
section

set_option autoImplicit false

noncomputable section

namespace Tile.Construction.Passes.Out.OutgoingEnvelope

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Passes.Out.CarriedWord (Content Marks render stage outMarks digVal sTarget)

open Tile.Construction.Select.SiteIndex (bits)

open Tile.Construction.Select.Select (Framed)

open Tile.Construction.Passes.Out.OutgoingSource (RunContext RunKind DelayRun NativeFrame SourcePiece Occurrence Engine WordVersion HandoffTarget travelReceiver)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root)

open Tile.Construction.Passes.Out.OutgoingLegs (Seg segs segAt legAt chainLegAt len tdnOff)

open Tile.Construction.Passes.Out.OutgoingFrames (legFrame)

open Tile.Construction.Passes.Out.OutgoingParity (runBit oddB)

open Tile.Construction.Travel.Word (stageWord stageVal chainVals slot)

open Tile.Construction.Travel.RouteOK (modeAt)

open Tile.Construction.Passes.Fan.StructuralWord (chainDigits chainId)

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

theorem stoppable_of_render (c : Content) (mk : Marks) :
    Tile.Construction.Passes.Delay.Generation.Stoppable (true :: bits (render c mk)) := by
  refine ⟨rfl, ?_⟩
  have := Tile.Construction.Dispatch.Cube.six_n_le_render c mk
  simp only [List.length_cons]
  have h6 : 6 ≤ (bits (render c mk)).length := by
    simp only [render, Tile.Construction.Select.SiteIndex.bits_append,
        Tile.Construction.Select.SiteIndex.bits_cons,
      List.length_append]
    have : ∀ a b : Bool, (Tile.Construction.Select.Select.encF
        (Tile.Construction.Passes.Out.CarriedWord.Sym.B a b)).length = 6 := by
      intro a b; cases a <;> cases b <;> rfl
    have := this (decide (mk.bstar = some 0)) (decide (mk.bdag = some 0))
    omega
  omega

section Handoff

variable {n : ℕ} {ρ : Root} {bay : Fin 3} {s idx i : ℕ} {frame frame' : NativeFrame}
  {ctx' : RunContext}

end Handoff

end Tile.Construction.Passes.Out.OutgoingEnvelope



end

end

-- source: Tile.Construction.Arm.Passes
section

set_option autoImplicit false

noncomputable section

namespace Tile.Construction.Arm.Passes

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Passes.Out.CarriedWord (Content Marks render stage outMarks digVal sTarget)

open Tile.Construction.Select.SiteIndex (bits)

open Tile.Construction.Passes.Out.OutgoingSource (RunContext RunKind DelayRun NativeFrame SourcePiece Occurrence Engine WordVersion HandoffTarget travelReceiver OutExit OutColumn EntryRef)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root CbpExit)

open Tile.Construction.Passes.Out.OutgoingLegs (Seg segs segAt legAt chainLegAt len tdnOff)

open Tile.Construction.Passes.Out.OutgoingFrames (legFrame)

open Tile.Construction.Passes.Out.OutgoingParity (runBit oddB)

open Tile.Construction.Travel.Word (stageWord stageVal chainVals slot)

open Tile.Construction.Travel.RouteOK (modeAt)

open Tile.Construction.Passes.Fan.StructuralWord (chainDigits chainId)

open Tile.Construction.Passes.Out.OutgoingEnvelope

section Handoff

variable {n : ℕ} {ρ : Root} {bay : Fin 3} {s idx i : ℕ} {frame frame' : NativeFrame}
  {ctx' : RunContext}

end Handoff

section Pass

variable {n : ℕ} {ρ : Root} {bay : Fin 3} {s idx i : ℕ} {f : NativeFrame}

theorem delayEnd_context (run : DelayRun) :
    ∀ P ∈ delayEnd run, P.context = ⟨run.word, .delay run⟩ := by
  unfold delayEnd
  split
  · intro P hP; simp only [List.mem_singleton] at hP; subst hP; rfl
  · intro P hP
    rcases List.mem_cons.mp hP with rfl | hP
    · rfl
    · split at hP
      · simp only [List.mem_singleton] at hP; subst hP; rfl
      · simp at hP
  · intro P hP; simp at hP

/-- Every piece of a pass has the pass's run context. -/
theorem pass_context (ctx : RunContext)
    (hw : ∀ run, ctx.kind = .delay run → ctx = ⟨run.word, .delay run⟩) :
    ∀ P ∈ passPieces ctx, P.context = ctx := by
  obtain ⟨w, k⟩ := ctx
  cases k with
  | out side odd =>
      intro P hP
      simp only [passPieces, outPieces] at hP
      split at hP
      · simp only [List.mem_append, List.mem_map, List.mem_finRange, true_and, List.mem_cons,
          List.mem_singleton, List.not_mem_nil, or_false] at hP
        rcases hP with ⟨c, rfl⟩ | rfl | rfl <;> rfl
      · simp at hP
  | lift1 p =>
      intro P hP
      simp only [passPieces, liftPieces] at hP
      split at hP
      · simp only [List.mem_singleton] at hP; subst hP; rfl
      · simp at hP
  | copy p pass mode =>
      intro P hP; simp only [passPieces, List.mem_singleton] at hP; subst hP; rfl
  | travel p mode =>
      intro P hP
      simp only [passPieces, travelPieces, List.mem_append, List.mem_map, List.mem_finRange,
        true_and] at hP
      rcases hP with ⟨c, rfl⟩ | hP
      · rfl
      · split at hP
        · simp only [List.mem_singleton] at hP; subst hP; rfl
        · simp at hP
  | delay run =>
      have h := hw run rfl
      simp only [RunContext.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      intro P hP
      simp only [passPieces, delayPieces, List.mem_append, List.mem_map, List.mem_finRange,
        true_and] at hP
      rcases hP with ⟨c, rfl⟩ | hP
      · rfl
      · exact delayEnd_context run P hP
  | tdm pass mode p =>
      intro P hP
      simp only [passPieces, List.mem_append, List.mem_map, List.mem_finRange, true_and,
        List.mem_singleton] at hP
      rcases hP with ⟨c, rfl⟩ | rfl <;> rfl
  | tdn pass p =>
      intro P hP
      simp only [passPieces, List.mem_append, List.mem_map, List.mem_finRange, true_and,
        List.mem_singleton] at hP
      rcases hP with ⟨c, rfl⟩ | rfl <;> rfl

end Pass

section Root

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

end Root

end Tile.Construction.Arm.Passes



end

end

-- source: Tile.Construction.Passes.Delay.ReturnParents
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.ReturnParents

open Tile.ATAM Tile.Geometry

open Tile.Checker.TreeStock (pos)

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.StructuralRoutePrefix

open Tile.Construction.Passes.Delay.StructuralRouteContinuation

open Tile.Construction.Passes.Delay.Stage.J

open Tile.Construction.Passes.Out.OutgoingSource (DelayRun SourcePiece)

open Tile.Construction.Passes.Lift.PaintChain (BondChain Bonds MoveMap)

noncomputable section

open Tile.Checker.TreeStock Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Delay.StructuralRouteTranslate

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame delayTile)

attribute [local irreducible] Tile.Construction.Passes.Lift.PaintChain.BondChain

theorem prefixPiece_shift (μ : Mode) (p : Parity) (k : DKey) (x : Int) :
    prefixPiece μ p k x 0 =
      (prefixPiece μ p k 31 0).map
        (translateMove (pos (x-31) 0 0)) := by
  apply List.ext_getElem
  · simp only [prefixPiece, List.length_map, List.length_finRange]
    exact prefixPoints_length x k
  · intro i hi hj
    have hbase : i < (prefixPoints 31 0 k).length := by
      simpa only [prefixPiece, List.length_map,
        List.length_finRange, prefixPoints_length x k] using hi
    have hpts := prefixPoints_shiftX 31 (x-31) k
    rw [show (31 : Int)+(x-31)=x by omega] at hpts
    simp only [prefixPiece, List.getElem_map, List.getElem_finRange]
    apply Prod.ext
    · funext d
      fin_cases d <;>
        simp [point, hpts, shiftX, translateMove, pos,
          Position.translate_apply] <;> omega
    · exact prefixTile_eq μ p k x
        ⟨i, by simpa only [prefixPoints_length x k] using hbase⟩

theorem lowerPiece_shift (μ : Mode) (p : Parity) (k : DKey)
    (first : Bool) (x : Int) :
    lowerPiece μ p k first x 0 =
      (lowerPiece μ p k first 31 0).map
        (translateMove (pos (x-31) 0 0)) := by
  apply List.ext_getElem
  · simp [lowerPiece, lowerPoints_length]
  · intro i hi hj
    have hbase : i < (lowerPoints 31 0 first).length := by
      simpa [lowerPiece, lowerPoints_length] using hi
    have hpts := lowerPoints_shiftX first 31 (x-31)
    rw [show (31 : Int)+(x-31)=x by omega] at hpts
    simp only [lowerPiece, List.getElem_map, List.getElem_finRange]
    apply Prod.ext
    · funext d
      fin_cases d <;>
        simp [point, hpts, shiftX, translateMove, pos,
          Position.translate_apply] <;> omega
    · exact lowerTile_eq μ p k first x
        ⟨i, by simpa only [lowerPoints_length first x] using hbase⟩

theorem westPiece_shift (μ : Mode) (p : Parity) (k : DKey)
    (x : Int) :
    westPiece μ p k x 0 =
      (westPiece μ p k 31 0).map
        (translateMove (pos (x-31) 0 0)) := by
  apply List.ext_getElem
  · simp [westPiece]
  · intro i hi hj
    simp only [westPiece, List.getElem_map, List.getElem_finRange]
    apply Prod.ext
    · funext d
      fin_cases d <;> simp [translateMove, pos,
        Position.translate_apply] <;> ring
    · rfl

theorem segmentPiece_shift (μ : Mode) (p : Parity) (k : DKey)
    (first : Bool) (x : Int) :
    segmentPiece μ p k first x 0 =
      (segmentPiece μ p k first 31 0).map
        (translateMove (pos (x-31) 0 0)) := by
  simp only [segmentPiece, List.map_append, List.map_singleton]
  rw [lowerPiece_shift, westPiece_shift]
  congr 1
  apply congrArg List.singleton
  apply Prod.ext
  · funext d
    fin_cases d <;> simp [translateMove, pos, Position.translate] <;> ring
  · rfl

end

end Tile.Construction.Passes.Delay.ReturnParents



end

-- source: Tile.Construction.Passes.Delay.AdjacentConsistent
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.AdjacentConsistent

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Delay.DepositRepairGeometry

open Tile.Construction.Passes.Delay.StageGeometry

open Tile.Construction.Passes.Fan.StructuralGuide (Pt)

open Tile.ATAM Tile.Geometry

open Tile.Construction.Passes.Out.OutgoingSource

/-- Without the first-pass cap, the OLD source's excursion corners
    start at y=-1 or higher, for every legal positive offset. -/
theorem old_nonfirst_y_lower (v : Int) (bit final : Bool)
    (hv : 1 ≤ v) :
    ∀ q ∈ excursionCorners 31 0 v bit false final, -1 ≤ q.2.1 := by
  cases bit <;> cases final <;>
    simp [excursionCorners] <;> omega

/-- The complete REPAIRED nonfirst corner list, including the inserted
    detour and the retained tail, has y>=2. -/
theorem nonfirst_corners_y_lower (v : Int) (bit final : Bool)
    (hv : 1 ≤ v) :
    ∀ q ∈ corners v bit false final, 2 ≤ q.2.1 := by
  have hold :
      ∀ q ∈ (excursionCorners 31 0 v bit false final).map
        Tile.Construction.Passes.Delay.DepositRepairGeometry.translate, 2 ≤ q.2.1 := by
    intro q hq
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hq
    have hy := old_nonfirst_y_lower v bit final hv r hr
    simp only [Tile.Construction.Passes.Delay.DepositRepairGeometry.translate]
    omega
  have hhead :
      ∀ q ∈ ([(31,2,0),(32,2,0)] : List Tile.Construction.Passes.Fan.StructuralGuide.Pt), 2 ≤
          q.2.1 := by
    decide
  have hdet :
      ∀ q ∈
        (if final then
          [(51,v+4,3),(51,v+4+1,3),(51,v+4+1,1),(51,v+4,1)]
        else [(46,v+4+1,3),(46,v+4+1,1),(46,v+4,1)] :
          List Tile.Construction.Passes.Fan.StructuralGuide.Pt), 2 ≤ q.2.1 := by
    cases final <;> simp <;> omega
  have htl :
      ∀ q ∈
        (if final then [] else
          [(31,5,1),(31,2,1),(31,2,5),(32,2,5),(32,8,5)] :
          List Tile.Construction.Passes.Fan.StructuralGuide.Pt), 2 ≤ q.2.1 := by
    cases final <;> decide
  intro q hq
  simp only [corners,repairedExcursionCorners,List.mem_append] at hq
  rcases hq with (h0 | hm) | ht
  · exact hhead q h0
  · rcases hm with (hpre | hdetour) | hpost
    · exact hold q (List.mem_of_mem_take hpre)
    · exact hdet q hdetour
    · exact hold q (List.mem_of_mem_drop hpost)
  · exact htl q ht

/-- The original At clause supplies the exact run frame, generation, original
word length and stopping bound; none is an independent caller premise. -/
theorem at_delay_source_data
    {n : Nat} {root : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Root} {bay : Fin 3}
    {s idx i : Nat} (run : DelayRun) (f : NativeFrame)
    (hA : Tile.Construction.Passes.Out.OutgoingEnvelope.At n root bay s idx i
      ⟨run.word,.delay run⟩ f) :
    f = run.frame ∧ run.generation = i ∧
      run.original.bits.length = Tile.Construction.Model.Scale.wordLengthR5 n ∧
      Tile.Construction.Passes.Delay.Generation.Stoppable run.original.bits ∧
      run.generation ≤
        Tile.Construction.Passes.Delay.Generation.lastGeneration run.original.bits := by
  have hcl := hA.2.2.2.2
  cases hs : Tile.Construction.Passes.Out.OutgoingLegs.segAt bay idx with
  | dly j =>
      rw [hs] at hcl
      obtain ⟨r,hctx,hframe,_,hg,_,hw,hG⟩ := hcl
      have hr : r = run := by
        have hk := congrArg RunContext.kind hctx
        simpa only [RunContext.kind,
          Tile.Construction.Passes.Out.OutgoingSource.RunKind.delay.injEq] using hk.symm
      subst r
      have hlen := hA.2.2.1
      change (Tile.Construction.Passes.Delay.Word.stageRow run.original.bits
          run.generation).length = _ at hlen
      rw [Tile.Construction.Passes.Delay.Word.stageRow_length] at hlen
      refine ⟨hframe,hg,hlen,?_,hG⟩
      rw [hw]
      exact Tile.Construction.Passes.Out.OutgoingEnvelope.stoppable_of_render _ _
  | out =>
      rw [hs] at hcl
      cases hcl.2.2.1
  | lift =>
      rw [hs] at hcl
      rcases hcl.2 with ⟨_,⟨p,hk⟩,_⟩ |
        ⟨_,⟨p,hk⟩,_⟩ | ⟨_,⟨p,hk⟩,_⟩ <;>
        cases hk
  | trv j =>
      rw [hs] at hcl
      rcases hcl with ⟨_,_,⟨p,hk⟩,_⟩
      cases hk
  | tdm j =>
      rw [hs] at hcl
      rcases hcl with ⟨_,_,p,hk,_⟩
      cases hk
  | tdn =>
      rw [hs] at hcl
      rcases hcl with ⟨_,_,p,hk,_⟩
      cases hk

/-- Source frames of consecutive generations differ by exactly the native row pitch. -/
theorem next_frame (run : DelayRun) :
    run.next.frame = run.frame.shift (Tile.Checker.TreeStock.pos 0 17 0) := by
  have shift_shift (f : NativeFrame) (a b : Position 3) :
      (f.shift a).shift b = f.shift (a+b) :=
    congrArg (fun origin => (⟨origin,f.turn⟩ : NativeFrame))
      (Tile.Construction.Tower.PredSeams.frame_shift_place f a b)
  change run.entryFrame.shift (Tile.Checker.TreeStock.pos 0 (17*((run.generation+1:Nat):Int)) 0) =
    (run.entryFrame.shift (Tile.Checker.TreeStock.pos 0 (17*(run.generation:Int)) 0)).shift
      (Tile.Checker.TreeStock.pos 0 17 0)
  rw [shift_shift]
  congr 1
  funext k
  fin_cases k <;> simp [Tile.Checker.TreeStock.pos] <;> ring

/-- A physical source handoff between two DELAY contexts is exactly the
original generation successor; final deposits hand off to TRAVEL instead. -/
theorem delay_source_next
    (piece : SourcePiece) (run run' : DelayRun) (f f' : NativeFrame)
    (hk : piece.context.kind = .delay run)
    (hn : piece.handoff f = some (.outgoing ⟨run'.word,.delay run'⟩ f')) :
    run' = run.next ∧ f' = run.next.frame := by
  cases piece
  case delayIdle r ph key =>
    simp only [SourcePiece.context,RunKind.delay.injEq] at hk
    subst r
    simp only [SourcePiece.handoff,Option.some.injEq,HandoffTarget.outgoing.injEq,
      RunContext.mk.injEq,RunKind.delay.injEq] at hn
    exact ⟨hn.1.2.symm,hn.2.symm⟩
  case delayTail r dep cont =>
    simp only [SourcePiece.context,RunKind.delay.injEq] at hk
    subst r
    simp only [SourcePiece.handoff,Option.some.injEq,HandoffTarget.outgoing.injEq,
      RunContext.mk.injEq,RunKind.delay.injEq] at hn
    exact ⟨hn.1.2.symm,hn.2.symm⟩
  case delayNew r dep =>
    simp only [SourcePiece.handoff] at hn
    split at hn <;> simp at hn
  all_goals first
    | (simp [SourcePiece.context] at hk; done)
    | (simp [SourcePiece.handoff] at hn; done)

/-- The actual last-piece handoff pins the next DELAY run and its frame.
This is an implication from the retained source edge, not a successor-existence
claim for arbitrary runs. -/
theorem delay_next_eq
    (run run' : DelayRun) (f f' : NativeFrame)
    (hn : Tile.Construction.Arm.Passes.passNext ⟨run.word,.delay run⟩ f =
      some (.outgoing ⟨run'.word,.delay run'⟩ f')) :
    run' = run.next ∧ f' = run.frame.shift (Tile.Checker.TreeStock.pos 0 17 0) := by
  cases hl : (Tile.Construction.Arm.Passes.passPieces ⟨run.word,.delay run⟩).getLast? with
  | none => simp only [Tile.Construction.Arm.Passes.passNext,hl,Option.bind_none] at hn; cases hn
  | some piece =>
    have hmem := List.mem_of_getLast? hl
    have hp := Tile.Construction.Arm.Passes.pass_context ⟨run.word,.delay run⟩
      (by intro r hr; cases RunKind.delay.inj hr; rfl) piece hmem
    have hh : piece.handoff f = some (.outgoing ⟨run'.word,.delay run'⟩ f') := by
      simpa only [Tile.Construction.Arm.Passes.passNext,hl,Option.bind_some] using hn
    obtain ⟨hr,hf⟩ := delay_source_next piece run run' f f'
      (congrArg RunContext.kind hp) hh
    exact ⟨hr,hf.trans (next_frame run)⟩

/-- Only the source idle/tail handoffs stay in DELAY. -/
theorem delay_source_continuing
    (piece : SourcePiece) (run run' : DelayRun) (f f' : NativeFrame)
    (hk : piece.context.kind = .delay run)
    (hn : piece.handoff f = some (.outgoing ⟨run'.word,.delay run'⟩ f')) :
    Tile.Construction.Passes.Delay.West.continuing run.key = true := by
  cases piece
  case delayIdle r ph key =>
    simp only [SourcePiece.context,RunKind.delay.injEq] at hk
    subst r
    rw [key]
    rfl
  case delayTail r dep cont =>
    simp only [SourcePiece.context,RunKind.delay.injEq] at hk
    subst r
    exact cont
  case delayNew r dep =>
    simp only [SourcePiece.handoff] at hn
    split at hn <;> simp at hn
  all_goals first
    | (simp [SourcePiece.context] at hk; done)
    | (simp [SourcePiece.handoff] at hn; done)

/-- An actual next-DELAY edge produces continuing, rather than assuming it. -/
theorem continuing_of_delay_next
    (run run' : DelayRun) (f f' : NativeFrame)
    (hn : Tile.Construction.Arm.Passes.passNext ⟨run.word,.delay run⟩ f =
      some (.outgoing ⟨run'.word,.delay run'⟩ f')) :
    Tile.Construction.Passes.Delay.West.continuing run.key = true := by
  cases hl : (Tile.Construction.Arm.Passes.passPieces ⟨run.word,.delay run⟩).getLast? with
  | none => simp only [Tile.Construction.Arm.Passes.passNext,hl,Option.bind_none] at hn; cases hn
  | some piece =>
    have hp := Tile.Construction.Arm.Passes.pass_context ⟨run.word,.delay run⟩
      (by intro r hr; cases RunKind.delay.inj hr; rfl) piece (List.mem_of_getLast? hl)
    have hh : piece.handoff f = some (.outgoing ⟨run'.word,.delay run'⟩ f') := by
      simpa only [Tile.Construction.Arm.Passes.passNext,hl,Option.bind_some] using hn
    exact delay_source_continuing piece run run' f f' (congrArg RunContext.kind hp) hh

namespace LegacyAtlas

open Tile.ATAM Tile.Geometry

open Tile.Checker.TreeStock (pos)

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Delay.StructuralRoutePrefix

open Tile.Construction.Passes.Delay.StructuralRouteContinuation

open Tile.Construction.Passes.Delay.StageGeometry

open Tile.Construction.Passes.Delay.SegmentGeometry

open Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Passes.Out.OutgoingEnvelope

open Tile.Construction.Arm.Passes

theorem source_length (run : DelayRun) :
    run.word.bits.length = run.original.bits.length := by
  exact Tile.Construction.Passes.Delay.Word.stageRow_length run.original.bits run.generation

theorem source_key (run : DelayRun) :
    run.key =
      Tile.Construction.Passes.Delay.Word.passKey run.original.bits run.generation :=
  Tile.Construction.Passes.Delay.Generation.run_key_eq run

theorem source_parity (run : DelayRun) :
    run.parity = Tile.Construction.Passes.Delay.Stage.par run.entryParity run.generation := rfl

theorem origin_coords (L : Nat) (c : Fin L) :
    columnOrigin L c.val = pos (32 * (c.val : Int)) 0 0 := by
  exact Tile.Construction.Dispatch.Cube.columnOrigin_coords L c.val c.isLt

/-- The actual forward column c, normalized in the old suffix atlas.
    A single coordinate identity, with L positive because c : Fin L. -/
theorem station_coordinate (run : DelayRun)
    (c : Fin run.word.bits.length) (q : Position 3) :
    atlasSite run (Position.translate
       (columnOrigin run.word.bits.length c.val) q) =
      Position.translate
        (Tile.Construction.Passes.Delay.Stage.ofs (-32 * ((run.original.bits.length - 1 - c.val :
            Nat) : Int))
          (17 * (run.generation : Int))) q := by
  rw [origin_coords]
  have hl := source_length run
  have hc := c.isLt
  dsimp [atlasSite]
  funext i
  fin_cases i <;>
    simp [Position.translate_apply, Tile.Construction.Passes.Delay.Stage.ofs, pos] <;> omega

/-- Actual source output at c is delta(stateAt(current prefix),read[c]).
    This is a generic arbitrary-list induction, not phase enumeration. -/
theorem bitRun_at {State : Type}
    (δ : State → Bool → Bool × State) :
    ∀ (s : State) (w : List Bool) (c : Nat) (hc : c < w.length),
    (bitRun δ s w).1[c]? =
      some (δ (Tile.Construction.Passes.Out.OutgoingSource.controlAt δ s w c) (w[c]'hc)).1 := by
  intro s w
  induction w generalizing s with
  | nil =>
      intro c hc
      simp at hc
  | cons b bs ih =>
      intro c hc
      cases c with
      | zero => simp [bitRun, Tile.Construction.Passes.Out.OutgoingSource.controlAt]
      | succ c =>
          have hc' : c < bs.length := by simpa only [List.length_cons,Nat.succ_lt_succ_iff] using hc
          have hh := ih (δ s b).2 c hc'
          simpa [bitRun, Tile.Construction.Passes.Out.OutgoingSource.controlAt, List.take_succ_cons]
              using hh

/-- The next-stage row, at *this actual column*, is precisely the
    installed transition's written bit. No free output agreement. -/
theorem stage_written_at (run : DelayRun)
    (c : Fin run.word.bits.length) :
    ((Tile.Construction.Passes.Delay.Word.stageRow run.original.bits
        (run.generation+1))[c.val]?).getD false =
      (delta
        (Engine.stateAt (.delay run.initial) run.word.bits c.val)
        (run.word.bits[c.val]'c.isLt)).1 := by
  have hrun :
      Tile.Construction.Passes.Delay.Word.stageRow run.original.bits
        (run.generation+1) =
        Engine.output (.delay run.initial) run.word.bits := by
    change
      (Tile.Construction.Passes.Delay.Word.run run.initial run.word.bits).1 =
        (bitRun delta run.initial run.word.bits).1
    rw [Tile.Construction.Passes.Delay.Generation.bitRun_delay_eq]
  rw [hrun]
  have ht := bitRun_at delta run.initial run.word.bits c.val c.isLt
  have he :
      (Engine.output (.delay run.initial) run.word.bits)[c.val]? =
        some (delta
          (Engine.stateAt (.delay run.initial) run.word.bits c.val)
          (run.word.bits[c.val]'c.isLt)).1 := by
    exact ht
  rw [he]
  rfl

theorem station_read_write (run : DelayRun)
    (c : Fin run.word.bits.length) :
    Tile.Construction.Passes.Delay.Stage.rowBit run.original.bits run.generation
         (run.original.bits.length - 1 - c.val) =
        run.word.bits[c.val]'c.isLt ∧
    Tile.Construction.Passes.Delay.Stage.rowBit run.original.bits (run.generation+1)
         (run.original.bits.length - 1 - c.val) =
      (delta
        (Engine.stateAt (.delay run.initial) run.word.bits c.val)
        (run.word.bits[c.val]'c.isLt)).1 := by
  have hl := source_length run
  have hi : run.original.bits.length - 1 -
      (run.original.bits.length - 1 - c.val) = c.val := by omega
  constructor
  · unfold Tile.Construction.Passes.Delay.Stage.rowBit
    rw [hi]
    change ((run.word.bits[c.val]?).getD false) = _
    rw [List.getElem?_eq_getElem c.isLt, Option.getD_some]
  · unfold Tile.Construction.Passes.Delay.Stage.rowBit
    rw [hi]
    exact stage_written_at run c

/-- EXACT actual source station's move membership -> old StCell.
    Tiles remain the original `delayTile`; only fst is projected. -/
theorem station_to_StCell
    (run : DelayRun) (c : Fin run.word.bits.length)
    (j : Fin 4) (m : SMove)
    (hm : m ∈ (SourcePiece.delayStation run c).moves j) :
    Tile.Construction.Passes.Delay.Stage.StCell run.entryParity run.original.bits run.generation
      (atlasSite run m.1) := by
  simp only [SourcePiece.moves] at hm
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hm
  let s := Engine.stateAt (.delay run.initial) run.word.bits c.val
  let b := run.word.bits[c.val]'c.isLt
  have hpos : u.1 ∈
      Tile.Construction.Passes.Delay.Positions.stationPositions run.parity b (delta s b).1 := by
    have hmem : u.1 ∈
        ((Tile.Construction.Passes.Delay.Station.stationPiece run.mode run.parity s b).map
            Prod.fst) :=
      List.mem_map_of_mem hu
    have he := Tile.Construction.Passes.Delay.Positions.localMoves_positions run.mode run.parity s b
    change (Tile.Construction.Passes.Delay.Station.stationPiece run.mode run.parity s b).map
        Prod.fst = _ at he
    rw [he] at hmem
    exact hmem
  obtain ⟨br,bw⟩ := station_read_write run c
  refine ⟨run.original.bits.length - 1 - c.val, by
      have hc := c.isLt
      rw [← source_length run] <;> omega,
    u.1, ?_, ?_⟩
  · change u.1 ∈ Tile.Construction.Passes.Delay.Positions.stationPositions
      (Tile.Construction.Passes.Delay.Stage.par run.entryParity run.generation)
      (Tile.Construction.Passes.Delay.Stage.rowBit run.original.bits run.generation
          (run.original.bits.length-1-c.val))
      (Tile.Construction.Passes.Delay.Stage.rowBit run.original.bits (run.generation+1)
          (run.original.bits.length-1-c.val))
    rw [← source_parity run,br,bw]
    exact hpos
  · exact station_coordinate run c u.1

/-- Position-only translation for any old source move. -/
theorem mem_translated
    (xs : List LMove) (v : Position 3)
    (m : LMove)
    (hm : m ∈ xs.map (Tile.Checker.FiniteSingletonTrace.translateMove v)) :
    ∃ q ∈ xs.map Prod.fst, m.1 = Position.translate v q := by
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hm
  exact ⟨u.1, List.mem_map_of_mem hu, rfl⟩

/-- One algebraic normalization, reused for prefix/fork/segment/head.
    The expression is source x, not a moved tile label. -/
theorem shift_to_atlas (run : DelayRun) (a k : Nat)
    (ha : a + k = run.word.bits.length - 1)
    (q : Position 3) :
    atlasSite run (Position.translate (pos (32*(a : Int)) 0 0) q) =
       Position.translate (Tile.Construction.Passes.Delay.Stage.ofs (-32*(k : Int))
          (17*(run.generation : Int))) q := by
  have hn := source_length run
  dsimp [atlasSite, Tile.Construction.Passes.Delay.Stage.ofs]
  funext d
  fin_cases d <;>
    simp [pos, Position.translate_apply] <;>
    omega

/-- The old route's original prefix (only when emitted by delayIdle),
    using the actual original prefixPiece_shift theorem. -/
theorem old_prefix_atlas (run : DelayRun)
    (hL : 0 < run.word.bits.length)
    (hcont : Tile.Construction.Passes.Delay.West.continuing run.key = true)
    (m : LMove)
    (hm : m ∈ prefixPiece run.mode run.parity run.key
      (32*(run.word.bits.length : Int)-1) 0) :
    Tile.Construction.Passes.Delay.Stage.PreCell run.original.bits run.generation
        (atlasSite run m.1) := by
  have hh := Tile.Construction.Passes.Delay.ReturnParents.prefixPiece_shift
    run.mode run.parity run.key
    (32*(run.word.bits.length : Int)-1)
  have he : (32*(run.word.bits.length : Int)-1)-31 =
      32*((run.word.bits.length - 1 : Nat) : Int) := by
    omega
  rw [hh, he] at hm
  obtain ⟨q,hq,hpos⟩ := mem_translated _ _ _ hm
  refine ⟨q, ?_, ?_⟩
  · change q ∈ prefixGeom (Tile.Construction.Passes.Delay.Word.passKey run.original.bits
       run.generation)
    rw [← source_key run]
    simp only [prefixGeom, hcont, ↓reduceIte,
      List.mem_append]
    left
    simpa only [Tile.Construction.Passes.Delay.StageGeometry.prefixPiece_positions] using hq
  · rw [hpos]
    simpa using shift_to_atlas run (run.word.bits.length-1) 0
      (by omega) q

/-- The fork actually emitted between original prefix and old segment 0. -/
theorem old_fork_atlas (run : DelayRun)
    (hL : 0 < run.word.bits.length)
    (hcont : Tile.Construction.Passes.Delay.West.continuing run.key = true) :
    Tile.Construction.Passes.Delay.Stage.PreCell run.original.bits run.generation
      (atlasSite run (pos (32*(run.word.bits.length : Int)-1) 8 5)) := by
  refine ⟨pos 31 8 5, ?_, ?_⟩
  · change pos 31 8 5 ∈
      prefixGeom (Tile.Construction.Passes.Delay.Word.passKey run.original.bits run.generation)
    rw [← source_key run]
    simp [prefixGeom,hcont]
  · have hx : 32*(run.word.bits.length : Int)-1 =
        32*((run.word.bits.length - 1 : Nat) : Int)+31 := by
      omega
    rw [hx]
    funext d
    fin_cases d <;> simp [atlasSite,Tile.Construction.Passes.Delay.Stage.ofs,
                        Position.translate_apply,pos] <;> omega

/-- Source segment at j=i+1, in the old retained reversed index sequence.
    Its old first flag is exactly the atlas i=0 flag. -/
theorem old_segment_atlas (run : DelayRun) (i : Nat)
    (hi : i < run.word.bits.length)
    (m : LMove)
    (hm : m ∈ segmentPiece run.mode run.parity run.key
      (decide (i+1=run.word.bits.length)) (32*((i+1 : Nat) : Int)-1) 0) :
    Tile.Construction.Passes.Delay.Stage.SegCell run.original.bits run.generation
      (atlasSite run m.1) := by
  have hshift := Tile.Construction.Passes.Delay.ReturnParents.segmentPiece_shift
    run.mode run.parity run.key
    (decide (i+1=run.word.bits.length))
    (32*((i+1 : Nat) : Int)-1)
  have hx : (32*((i+1 : Nat) : Int)-1)-31 = 32*(i : Int) := by omega
  rw [hshift,hx] at hm
  obtain ⟨q,hq,hpos⟩ := mem_translated _ _ _ hm
  refine ⟨run.original.bits.length-1-i, ?_, q, ?_, ?_⟩
  · rw [← source_length run]
    omega
  · have hq' : q ∈ segmentPositions (decide (i+1=run.word.bits.length)) := by
      rw [← Tile.Construction.Passes.Delay.SegmentGeometry.segmentPiece_positions]
      exact hq
    change q ∈ (if run.original.bits.length-1-i=0 then segGeomF else segGeomM)
    rw [← source_length run]
    by_cases hf : i+1=run.word.bits.length
    · have hz : run.word.bits.length-1-i=0 := by omega
      simpa only [hf,decide_true,if_pos hz] using hq'
    · have hz : run.word.bits.length-1-i≠0 := by omega
      simpa only [hf,decide_false,if_neg hz] using hq'
  · rw [hpos]
    rw [← source_length run]
    exact shift_to_atlas run i (run.word.bits.length-1-i)
      (by omega) q

/-- The head remains the actual original headPiece at x=-1. -/
theorem old_head_atlas (run : DelayRun)
    (m : LMove)
    (hm : m ∈ headPiece run.mode run.parity run.key
      (nextLaunch run.mode run.parity run.key) (-1) 0) :
    Tile.Construction.Passes.Delay.Stage.HeadCell run.original.bits run.generation
      (atlasSite run m.1) := by
  have hq : m.1 ∈ headGeom := by
    rw [← Tile.Construction.Passes.Delay.StageGeometry.headPiece_positions]
    exact List.mem_map_of_mem hm
  refine ⟨m.1,hq,?_⟩
  dsimp [atlasSite, Tile.Construction.Passes.Delay.Stage.ofs]
  rw [source_length]

/-- The LITERAL source fork + reversed segments + head from
    Tile.Construction.Passes.Delay.Cube.drop_continuing; no fabricated successor or gate. -/
theorem old_rest_atlas (run : DelayRun)
    (hL : 0 < run.word.bits.length)
    (hcont : Tile.Construction.Passes.Delay.West.continuing run.key = true)
    (m : LMove)
    (hm : m ∈
      ([(pos (32*(run.word.bits.length : Int)-1) 8 5,
          tailForkTile run.mode run.parity run.key)] ++
      ((List.range run.word.bits.length).reverse.flatMap fun i =>
        segmentPiece run.mode run.parity run.key
          (decide (i+1=run.word.bits.length))
          (32*((i+1 : Nat) : Int)-1) 0) ++
      headPiece run.mode run.parity run.key
        (nextLaunch run.mode run.parity run.key) (-1) 0)) :
    Tile.Construction.Passes.Delay.Stage.PreCell run.original.bits run.generation
        (atlasSite run m.1) ∨
    Tile.Construction.Passes.Delay.Stage.SegCell run.original.bits run.generation
        (atlasSite run m.1) ∨
    Tile.Construction.Passes.Delay.Stage.HeadCell run.original.bits run.generation
        (atlasSite run m.1) := by
  simp only [List.mem_append,List.mem_singleton] at hm
  rcases hm with (rfl | hm) | hm
  · exact Or.inl (old_fork_atlas run hL hcont)
  · obtain ⟨i,hi,hs⟩ := List.mem_flatMap.mp hm
    have hi' : i < run.word.bits.length :=
      List.mem_range.mp (List.mem_reverse.mp hi)
    exact Or.inr (Or.inl (old_segment_atlas run i hi' m hs))
  · exact Or.inr (Or.inr (old_head_atlas run m hm))

/-- The source has a true prefix and a legal route key, as given by
    the incoming actual At in the public theorem. -/
theorem continue_atlas (run : DelayRun)
    (hL : 0 < run.word.bits.length)
    (hcont : Tile.Construction.Passes.Delay.West.continuing run.key = true)
    (m : LMove)
    (hm : m ∈ continuingPiece run.mode run.parity run.key
      0 0 run.word.bits.length) :
    Tile.Construction.Passes.Delay.Stage.PreCell run.original.bits run.generation
        (atlasSite run m.1) ∨
    Tile.Construction.Passes.Delay.Stage.SegCell run.original.bits run.generation
        (atlasSite run m.1) ∨
    Tile.Construction.Passes.Delay.Stage.HeadCell run.original.bits run.generation
        (atlasSite run m.1) := by
  rcases Tile.Construction.Passes.Delay.Cube.mem_continuing run.mode run.parity
      run.key run.word.bits.length hm with hp | hr
  · exact Or.inl (old_prefix_atlas run hL hcont m (by
      simpa [sub_eq_add_neg,add_comm,add_left_comm,add_assoc] using hp))
  · exact old_rest_atlas run hL hcont m (by simpa [sub_eq_add_neg,add_comm,add_left_comm,add_assoc]
                                              using hr)

/-- The *entire actual idle route* is included in the old atlas.
    This is not a claim about any repaired deposit prefix. -/
theorem delayIdle_to_RoundCell
    (run : DelayRun) (phase : Nat) (key : run.key = .idle phase)
    (j : Fin 4) (m : SMove)
    (hm : m ∈ (SourcePiece.delayIdle run phase key).moves j)
    (hw : Tile.Construction.Passes.Delay.Generation.Stoppable run.original.bits)
    (hg : run.generation ≤ Tile.Construction.Passes.Delay.Stage.lastPass run.original.bits) :
    Tile.Construction.Passes.Delay.Stage.RoundCell run.entryParity run.original.bits run.generation
      (atlasSite run m.1) := by
  have hlt : run.generation < Tile.Construction.Passes.Delay.Stage.lastPass run.original.bits :=
    Tile.Construction.Passes.Delay.Generation.lt_of_idle run hw hg key
  have hc : Tile.Construction.Passes.Delay.West.continuing run.key = true := by
    rw [key]; rfl
  simp only [SourcePiece.moves] at hm
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hm
  have hu' : u ∈ continuingPiece run.mode run.parity run.key
      0 0 run.word.bits.length := by
    rw [key]
    exact hu
  have hL : 0 < run.word.bits.length := by rw [source_length]; have := hw.2; omega
  have hh := continue_atlas run hL hc u hu'
  right; left
  exact ⟨hlt,hh⟩

/-- The *actual retained tail*, after the original prefix deletion.
    Uses the checked drop_continuing lemma. -/
theorem delayTail_to_RoundCell
    (run : DelayRun)
    (deposit : ∃ ph bit first final,
      run.key = .deposit ph bit first final)
    (continuing : Tile.Construction.Passes.Delay.West.continuing run.key = true)
    (j : Fin 4) (m : SMove)
    (hm : m ∈ (SourcePiece.delayTail run deposit continuing).moves j)
    (hw : Tile.Construction.Passes.Delay.Generation.Stoppable run.original.bits)
    (hg : run.generation ≤ Tile.Construction.Passes.Delay.Stage.lastPass run.original.bits) :
    Tile.Construction.Passes.Delay.Stage.RoundCell run.entryParity run.original.bits run.generation
      (atlasSite run m.1) := by
  have hlt : run.generation < Tile.Construction.Passes.Delay.Stage.lastPass run.original.bits :=
    Tile.Construction.Passes.Delay.Generation.lt_of_continuing run hw hg continuing
  simp only [SourcePiece.moves] at hm
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hm
  rw [Tile.Construction.Passes.Delay.Cube.drop_continuing] at hu
  have hL : 0 < run.word.bits.length := by rw [source_length]; have := hw.2; omega
  have hh := old_rest_atlas run hL continuing u (by simpa
                                                      [sub_eq_add_neg,add_comm,add_left_comm,
                                                      add_assoc] using hu)
  right; left
  exact ⟨hlt,hh⟩

/-- The public entry is membership in the ACTUAL emitted delayPieces,
    not a free atlas-membership premise. -/
theorem emitted_old_to_round
    (run : DelayRun) (P : SourcePiece)
    (hP : P ∈ delayPieces run) (hOld : OldConstructor P)
    (j : Fin 4) (m : SMove) (hm : m ∈ P.moves j)
    (hw : Tile.Construction.Passes.Delay.Generation.Stoppable run.original.bits)
    (hg : run.generation ≤ Tile.Construction.Passes.Delay.Stage.lastPass run.original.bits) :
    Tile.Construction.Passes.Delay.Stage.RoundCell run.entryParity run.original.bits run.generation
      (atlasSite run m.1) := by
  unfold delayPieces at hP
  rcases List.mem_append.mp hP with hs | he
  · obtain ⟨c,hc,hP⟩ := List.mem_map.mp hs
    subst P
    exact Or.inl (station_to_StCell run c j m hm)
  · unfold delayEnd at he
    split at he
    · simp only [List.mem_singleton] at he
      subst P
      exact delayIdle_to_RoundCell run _ _ j m hm hw hg
    · rcases List.mem_cons.mp he with hnew | htail
      · subst P; cases hOld
      · split at htail
        · simp only [List.mem_singleton] at htail
          subst P
          exact delayTail_to_RoundCell run _ _ j m hm hw hg
        · simp at htail
    · simp at he

theorem place_inj (f : NativeFrame) : Function.Injective f.place := by
  intro a b h
  apply QuarterTurn.rotatePosition_injective (Tile.Construction.Native.QT.rhoPow f.turn.val)
  exact add_left_cancel h

/-- Rebase a physical collision in two genuine consecutive source frames
into a collision in the same old stage atlas. No tile is changed. -/
theorem next_atlas_eq (run : DelayRun) (m t : SMove)
    (he : run.frame.place m.1 = run.next.frame.place t.1) :
    atlasSite run m.1 = atlasSite run.next t.1 := by
  change (run.entryFrame.shift (pos 0 (17*(run.generation:Int)) 0)).place m.1 =
    (run.entryFrame.shift (pos 0 (17*((run.generation+1:Nat):Int)) 0)).place t.1 at he
  rw [Tile.Construction.Tower.PredSeams.frame_shift_place,
      Tile.Construction.Tower.PredSeams.frame_shift_place] at he
  have hp := place_inj run.entryFrame he
  have hlen : run.next.word.bits.length = run.word.bits.length := by
    rw [source_length,source_length]
    rfl
  unfold atlasSite
  rw [hlen]
  funext d
  have hd := congrFun hp d
  fin_cases d <;>
    simp [Tile.Construction.Passes.Delay.Stage.ofs,pos,Position.translate_apply,DelayRun.next]
        at * <;> omega

/-- Retained old components of two actual consecutive DELAY passes are
position-disjoint. The original edge, At and exact emitted memberships supply
all atlas hypotheses. Repaired deposit prefixes are intentionally excluded. -/
theorem adjacent_old_positions_ne_proof
    {n : Nat} {root : Dispatch.Root} {bay : Fin 3} {s idx i : Nat}
    (run run' : DelayRun) (f f' : NativeFrame)
    (hA : At n root bay s idx i ⟨run.word,.delay run⟩ f)
    (hn : passNext ⟨run.word,.delay run⟩ f = some (.outgoing ⟨run'.word,.delay run'⟩ f'))
    (P Q : SourcePiece) (hP : P ∈ delayPieces run) (hQ : Q ∈ delayPieces run')
    (hoP : OldConstructor P) (hoQ : OldConstructor Q)
    (m t : SMove) (hm : m ∈ P.moves f.turn) (ht : t ∈ Q.moves f'.turn) :
    f.place m.1 ≠ f'.place t.1 := by
  obtain ⟨hf,_,_,hw,hg⟩ := at_delay_source_data run f hA
  have hc := continuing_of_delay_next run run' f f' hn
  obtain ⟨hr,hfr⟩ := delay_next_eq run run' f f' hn
  subst run'
  have hfr' : f' = run.next.frame := hfr.trans (next_frame run).symm
  subst f
  subst f'
  have hlt := Tile.Construction.Passes.Delay.Generation.lt_of_continuing run hw hg hc
  have hg' : run.next.generation ≤ Tile.Construction.Passes.Delay.Stage.lastPass
      run.original.bits := by
    change run.generation+1 ≤ _
    exact hlt
  have hw' : Tile.Construction.Passes.Delay.Generation.Stoppable run.next.original.bits := hw
  have ha := emitted_old_to_round run P hP hoP _ m hm hw hg
  have hb := emitted_old_to_round run.next Q hQ hoQ _ t ht hw' hg'
  intro he
  have he' := next_atlas_eq run m t (by simpa only [next_frame] using he)
  rw [← he'] at hb
  exact Tile.Construction.Passes.Delay.Stage.round_apart hw.1 hw.2
      (by change run.generation < run.generation+1; omega)
    hg' ha hb

end LegacyAtlas

end Tile.Construction.Passes.Delay.AdjacentConsistent



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Passes in
open Tile.Construction.Passes.Delay in
open Tile.Construction.Passes.Delay.AdjacentConsistent in
open Tile.Construction.Passes.Delay.AdjacentConsistent.LegacyAtlas in
open Tile.Construction.Passes.Delay.Control in
open Tile.Construction.Passes.Delay.StructuralRouteGeometry in
open Tile.Construction.Passes.Delay.DepositRepairGeometry in
open Tile.Construction.Passes.Delay.StageGeometry in
open Tile.Construction.Passes.Fan.StructuralGuide (Pt) in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Construction.Passes.Out.OutgoingSource in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.TreeStock (pos) in
open Tile.Construction.Passes.Delay.Control in
open Tile.Construction.Passes.Delay.StructuralRouteGeometry in
open Tile.Construction.Passes.Delay.StructuralRoutePrefix in
open Tile.Construction.Passes.Delay.StructuralRouteContinuation in
open Tile.Construction.Passes.Delay.StageGeometry in
open Tile.Construction.Passes.Delay.SegmentGeometry in
open Tile.Construction.Passes.Out.OutgoingSource in
open Tile.Construction.Passes.Out.OutgoingEnvelope in
open Tile.Construction.Arm.Passes in
theorem solution :
    ∀ {n : Nat} {root : Dispatch.Root} {bay : Fin 3} {s idx i : Nat}
    (run run' : DelayRun) (f f' : NativeFrame)
    (hA : At n root bay s idx i ⟨run.word,.delay run⟩ f)
    (hn : passNext ⟨run.word,.delay run⟩ f = some (.outgoing ⟨run'.word,.delay run'⟩ f'))
    (P Q : SourcePiece) (hP : P ∈ delayPieces run) (hQ : Q ∈ delayPieces run')
    (hoP : OldConstructor P) (hoQ : OldConstructor Q)
    (m t : SMove) (hm : m ∈ P.moves f.turn) (ht : t ∈ Q.moves f'.turn),
    f.place m.1 ≠ f'.place t.1 :=
  @Tile.Construction.Passes.Delay.AdjacentConsistent.LegacyAtlas.adjacent_old_positions_ne_proof
end
