-- Prove2me | solution 1 for Tile.Construction.Arm.OwnReceiverApart.arm_ne_role
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-25T21:38:19.4182+00:00
-- url     : https://prove2.me/submissions/61016778-c132-4c98-9b1a-965e07f6a3bf

import Definitions.hex_63.hex_36.Def_Tile_Construction_Intake_LaneExtra
import Definitions.hex_bf.hex_b6.Def_Tile_Construction_Probe_TailScheduleBounds
import Theorems.hex_31.hex_0e.Thm_Tile_Construction_Travel_TrvCodebook_codebook
import Definitions.hex_5f.hex_cd.Def_Tile_Construction_Prefix_StationCellBounds
import Definitions.hex_93.hex_56.Def_Tile_Construction_Return_TemplateTurns
import Definitions.hex_e1.hex_96.Def_Tile_Construction_Probe_RegionBounds
import Definitions.hex_68.hex_6f.Def_Tile_Construction_Arm_Trajectory_grp
import Definitions.hex_f4.hex_e3.Def_Tile_Construction_Chain_TemplateBoxes
import Theorems.hex_3d.hex_91.Thm_Tile_Construction_Arm_OwnReceiverApart_o_home_high
import Theorems.hex_42.hex_50.Thm_Tile_Construction_Intake_ReceiverCube_receiverCube
import Theorems.hex_69.hex_80.Thm_Tile_Construction_Passes_Out_OutgoingEnvelope_std_piece_box
import Theorems.hex_f1.hex_48.Thm_Tile_Construction_Passes_Delay_Cube_delay_moves_box
import Theorems.hex_d0.hex_f1.Thm_Tile_Construction_Arm_Cube_env_face
import Theorems.hex_18.hex_7a.Thm_Tile_Construction_Intake_OwnIntakeCd_q6_piece_geom
import Theorems.hex_84.hex_64.Thm_Tile_Construction_Probe_TailSchedule_completeScheduleS_positions
import Definitions.hex_ce.hex_26.Def_Tile_Construction_Native_ProbeTailLawU
import Theorems.hex_fd.hex_36.Thm_Tile_Construction_Passes_Out_Word_bterm_output

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Geometry.Segments
section

set_option autoImplicit false

namespace Tile.Geometry.Segments

/-- Source interpolation stays in the endpoint box, even before imposing the
axis-alignment invariant on the source waypoints. -/
theorem axisSegment_inBox (a b q : Pt) (hq : q ∈ axisSegment a b) : InBox a b q := by
  dsimp only [axisSegment] at hq
  by_cases hx : (b.1 - a.1 != 0) = true
  · simp only [hx, ite_true, ite_false] at hq
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq
    have hi := List.mem_range.mp hi
    have h := signedStep_bounds a.1 (b.1 - a.1) i hi
    have hab : a.1 + (b.1 - a.1) = b.1 := by omega
    rw [hab] at h
    change InBox a b _
    exact ⟨h.1, h.2.1, min_le_left _ _, le_max_left _ _,
      min_le_left _ _, le_max_left _ _⟩
  · simp only [hx, ite_false] at hq
    by_cases hy : (b.2.1 - a.2.1 != 0) = true
    · simp only [hy, ite_true, ite_false] at hq
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq
      have hi := List.mem_range.mp hi
      have h := signedStep_bounds a.2.1 (b.2.1 - a.2.1) i hi
      have hab : a.2.1 + (b.2.1 - a.2.1) = b.2.1 := by omega
      rw [hab] at h
      change InBox a b _
      exact ⟨min_le_left _ _, le_max_left _ _, h.1, h.2.1,
        min_le_left _ _, le_max_left _ _⟩
    · simp only [hy, ite_true, ite_false] at hq
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq
      have hi := List.mem_range.mp hi
      have h := signedStep_bounds a.2.2 (b.2.2 - a.2.2) i hi
      have hab : a.2.2 + (b.2.2 - a.2.2) = b.2.2 := by omega
      rw [hab] at h
      change InBox a b _
      exact ⟨min_le_left _ _, le_max_left _ _, min_le_left _ _,
        le_max_left _ _, h.1, h.2.1⟩

end Tile.Geometry.Segments



end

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

-- source: Tile.Construction.Travel.RouteOK
section

set_option autoImplicit false

namespace Tile.Construction.Travel.RouteOK

open Tile.Construction.Travel.TrvKey

open Tile.Construction.Travel.TrvControl (State written step finalKey initial FinalKey)

@[simp] theorem kind_bitS (v : Bool) : kind (bitS v) = .bit := by cases v <;> rfl

@[simp] theorem kind_sS (m : Bool) : kind (sS m) = .S := by cases m <;> rfl

@[simp] theorem kind_dS (x : Bool) : kind (dS x) = .D := by cases x <;> rfl

theorem runQ_cons (q : Q) (s : Sym) (l : List Sym) :
    runQ q (s :: l) = ((stepQ q s).1 :: (runQ (stepQ q s).2 l).1, (runQ (stepQ q s).2 l).2) := rfl

theorem cbSyms_append (a b : List Ctr) : cbSyms (a ++ b) = cbSyms a ++ cbSyms b := by
  induction a with
  | nil => rfl
  | cons c a ih => simp [cbSyms, ih]

theorem postSafe_append {l₁ l₂ : List Sym} (h₁ : PostSafe l₁) (h₂ : PostSafe l₂) :
    PostSafe (l₁ ++ l₂) := by
  intro s hs
  rcases List.mem_append.mp hs with h | h
  · exact h₁ s h
  · exact h₂ s h

theorem postSafe_ctr (c : Ctr) : PostSafe (ctrSyms c) := by
  induction c with
  | nil => intro s hs; simp [ctrSyms] at hs
  | cons x c ih =>
    obtain ⟨b, a⟩ := x
    intro s hs
    simp only [ctrSyms, List.mem_cons] at hs
    rcases hs with rfl | rfl | hs
    · simp
    · simp
    · exact ih s hs

theorem postSafe_sS_false : PostSafe [sS false] := by
  intro s hs
  simp only [List.mem_singleton] at hs
  subst hs
  simp

/-- `post` copies a post-safe list. -/
theorem run_post (k : Key) (l r : List Sym) (h : PostSafe l) :
    runQ (.post k) (l ++ r) = (l ++ (runQ (.post k) r).1, (runQ (.post k) r).2) := by
  induction l with
  | nil => rfl
  | cons s l ih =>
    have hs := h s (List.mem_cons_self ..)
    have ht : PostSafe l := fun x hx => h x (List.mem_cons_of_mem _ hx)
    have hstep : stepQ (.post k) s = (s, .post k) := by
      obtain ⟨h1, h2, h3⟩ := hs
      simp only [stepQ]
      cases hk : kind s <;> simp_all
    rw [List.cons_append, runQ_cons, hstep, ih ht]
    rfl

/-- `fin` copies everything. -/
theorem run_fin (k : Key) (l : List Sym) : runQ (.fin k) l = (l, .fin k) := by
  induction l with
  | nil => rfl
  | cons s l ih => simp [runQ, stepQ, ih]

theorem run_post_tail (k : Key) (tl : List Sym) (h : TailOK tl) :
    runQ (.post k) tl = (tl, .fin k) := by
  obtain ⟨r, rest, rfl, hr⟩ := h
  rw [run_post k r _ hr, runQ_cons]
  simp [stepQ, run_fin]

theorem step_pre_bit (st : Mode) (n : ℕ) (b : Bool) :
    stepQ (.pre st n) (bitS b) = (bitS b, .pre st n) := by cases b <;> rfl

theorem step_dec0 (idx : ℕ) (bor nz b : Bool) :
    stepQ (.dec idx bor false nz) (bitS b) = (bitS b, .dec idx bor true nz) := by
  cases b <;> rfl

theorem step_dec1 (idx : ℕ) (bor nz a : Bool) :
    stepQ (.dec idx bor true nz) (bitS a) =
      (bitS (if bor then !a else a), .dec idx (bor && !a) false (nz || if bor then !a else a)) := by
  cases a <;> cases bor <;> rfl

theorem step_term0 (idx : ℕ) (b : Bool) :
    stepQ (.term idx false) (bitS b) = (bitS b, .term idx true) := by cases b <;> rfl

theorem step_term1 (idx : ℕ) :
    stepQ (.term idx true) (bitS false) = (bitS false, .term idx false) := rfl

theorem step_scan0 (k : PK) (nz b : Bool) :
    stepQ (.scan k false nz) (bitS b) = (bitS b, .scan k true nz) := by
  cases b <;> cases nz <;> rfl

theorem step_scan1 (k : PK) (nz a : Bool) :
    stepQ (.scan k true nz) (bitS a) = (bitS a, .scan k false (nz || a)) := by
  cases a <;> cases nz <;> rfl

/-- The `pre` phase skips unstarred counters. -/
theorem run_pre (st : Mode) (cnt : ℕ) (cs : List Ctr) (r : List Sym)
    (hc : cnt + cs.length ≤ 15) :
    runQ (.pre st cnt) (cbSyms cs ++ r) =
      (cbSyms cs ++ (runQ (.pre st (cnt + cs.length)) r).1,
        (runQ (.pre st (cnt + cs.length)) r).2) := by
  induction cs generalizing cnt with
  | nil => rfl
  | cons c cs ih =>
    have hbits : ∀ (d : Ctr) (r' : List Sym) (n : ℕ),
        runQ (.pre st n) (ctrSyms d ++ r') = (ctrSyms d ++ (runQ (.pre st n) r').1,
          (runQ (.pre st n) r').2) := by
      intro d r' n
      induction d with
      | nil => rfl
      | cons x d ihd =>
        obtain ⟨b, a⟩ := x
        simp only [ctrSyms, List.cons_append, runQ_cons, step_pre_bit, ihd]
    simp only [List.length_cons] at hc
    have hlt : ¬ 15 < cnt + 1 := by omega
    simp only [cbSyms, List.cons_append, List.append_assoc, runQ_cons, stepQ, kind_sS, hlt,
      if_false, sS_a4, Bool.not_false, if_true]
    rw [hbits, ih (cnt + 1) (by omega)]
    simp only [List.length_cons]
    rw [show cnt + 1 + cs.length = cnt + (cs.length + 1) by omega]

/-- The `dec` phase decrements a counter. -/
theorem run_dec (idx : ℕ) (c : Ctr) (bor nz : Bool) (r : List Sym) :
    runQ (.dec idx bor false nz) (ctrSyms c ++ r) =
      (ctrSyms (decGo bor c).1 ++
          (runQ (.dec idx (decGo bor c).2 false (nz || anyW (decGo bor c).1)) r).1,
        (runQ (.dec idx (decGo bor c).2 false (nz || anyW (decGo bor c).1)) r).2) := by
  induction c generalizing bor nz with
  | nil => simp [ctrSyms, decGo, anyW]
  | cons x c ih =>
    obtain ⟨b, a⟩ := x
    simp only [ctrSyms, List.cons_append, runQ_cons, step_dec0, step_dec1, decGo, anyW]
    rw [ih]
    simp only [Bool.or_assoc]

/-- The `term` phase copies a zero counter. -/
theorem run_term (idx : ℕ) (c : Ctr) (hz : anyW c = false) (r : List Sym) :
    runQ (.term idx false) (ctrSyms c ++ r) =
      (ctrSyms c ++ (runQ (.term idx false) r).1, (runQ (.term idx false) r).2) := by
  induction c with
  | nil => rfl
  | cons x c ih =>
    obtain ⟨b, a⟩ := x
    simp only [anyW, Bool.or_eq_false_iff] at hz
    obtain ⟨ha, hc⟩ := hz
    subst ha
    simp only [ctrSyms, List.cons_append, runQ_cons, step_term0, step_term1, ih hc]

/-- The `scan` phase copies a counter and records a nonzero working digit. -/
theorem run_scan (k : PK) (c : Ctr) (nz : Bool) (r : List Sym) :
    runQ (.scan k false nz) (ctrSyms c ++ r) =
      (ctrSyms c ++ (runQ (.scan k false (nz || anyW c)) r).1,
        (runQ (.scan k false (nz || anyW c)) r).2) := by
  induction c generalizing nz with
  | nil => simp [ctrSyms, anyW]
  | cons x c ih =>
    obtain ⟨b, a⟩ := x
    simp only [ctrSyms, List.cons_append, runQ_cons, step_scan0, step_scan1, anyW]
    rw [ih]
    simp only [Bool.or_assoc]

/-- The unstarred counters after the current one, then the separator `S`,
start with an unmarked `S` followed by post-safe symbols. -/
theorem cb_sep (cs : List Ctr) (tl : List Sym) :
    ∃ m, cbSyms cs ++ sS false :: tl = sS false :: (m ++ tl) ∧ PostSafe m := by
  induction cs with
  | nil => exact ⟨[], rfl, fun s hs => by simp at hs⟩
  | cons c cs ih =>
    obtain ⟨m, hm, hs⟩ := ih
    refine ⟨ctrSyms c ++ sS false :: m, ?_, ?_⟩
    · simp only [cbSyms, List.cons_append, List.append_assoc, hm]
    · exact postSafe_append (postSafe_ctr c)
        (postSafe_append (l₁ := [sS false]) postSafe_sS_false hs)

theorem run_head (μ : Mode) (x y : Bool) (r : List Sym) :
    runQ (.d μ false) ([dS x, dS y] ++ r) =
      ([dS x, dS y] ++ (runQ (.pre μ 0) r).1, (runQ (.pre μ 0) r).2) := by
  simp [runQ, stepQ]

/-- **A `D`-mode pass**: on the starred counter `c` (index `|pre| + 1 ≤ 15`)
with no final borrow (value `≥ 1`), the pass writes the decremented counter
and ends with `contD` if the result is nonzero, `contT` if it is zero. -/
theorem dec_pass (x y : Bool) (pre : List Ctr) (c : Ctr) (post : List Ctr) (tl : List Sym)
    (hpre : pre.length < 15) (hb : (decGo true c).2 = false) (htl : TailOK tl) :
    runQ (.d .D false) (trvWord x y pre c post tl) =
      (trvWord x y pre (decGo true c).1 post tl,
        .fin (if anyW (decGo true c).1 then .contD else .contT)) := by
  obtain ⟨m, hm, hms⟩ := cb_sep post tl
  have hlt : ¬ 15 < 0 + pre.length + 1 := by omega
  rw [trvWord, run_head .D x y, run_pre .D 0 pre _ (by omega), runQ_cons]
  simp only [stepQ, kind_sS, hlt, if_false, sS_a4, Bool.not_true, Bool.false_eq_true]
  rw [run_dec, hm, runQ_cons]
  simp only [stepQ, kind_sS, hb, Bool.false_or, sS_a4, Bool.or_false, if_false,
    Bool.false_eq_true]
  rw [run_post _ m tl hms, run_post_tail _ tl htl]
  simp [trvWord, hm]

/-- **A `T`-mode pass ending the stage at a TDN key**: on a zero counter whose
program key is `tdn*`, the pass erases the star and ends with that key. -/
theorem term_pass_tdn (x y : Bool) (pre : List Ctr) (c : Ctr) (post : List Ctr) (tl : List Sym)
    (k : PK) (hpre : pre.length < 15) (hz : anyW c = false)
    (hk : prog (pre.length + 1) = some k) (htdn : k.isTdn = true) (htl : TailOK tl) :
    runQ (.d .T false) (trvWord x y pre c post tl) =
      (trvWord0 x y pre c post tl, .fin (exitKey k false)) := by
  obtain ⟨m, hm, hms⟩ := cb_sep post tl
  have hlt : ¬ 15 < 0 + pre.length + 1 := by omega
  rw [trvWord, run_head .T x y, run_pre .T 0 pre _ (by omega), runQ_cons]
  simp only [stepQ, kind_sS, hlt, if_false, sS_a4, Bool.not_true, Bool.false_eq_true]
  rw [run_term _ c hz, hm, runQ_cons]
  simp only [stepQ, kind_sS, sS_a4, Bool.or_false, if_false, Nat.zero_add, hk, htdn, if_true,
    Bool.false_eq_true]
  rw [run_post _ m tl hms, run_post_tail _ tl htl]
  simp [trvWord0, hm]

/-- **A `T`-mode pass moving to the next counter**: on a zero counter whose
program key `k` is not a TDN key, the pass erases the star, stars the next
counter `c'`, and ends with `exitKey k (c' ≠ 0)`. -/
theorem term_pass_move (x y : Bool) (pre : List Ctr) (c c' : Ctr) (post : List Ctr)
    (tl : List Sym) (k : PK) (hpre : pre.length < 15) (hz : anyW c = false)
    (hk : prog (pre.length + 1) = some k) (htdn : k.isTdn = false) (htl : TailOK tl) :
    runQ (.d .T false) (trvWord x y pre c (c' :: post) tl) =
      (trvWord x y (pre ++ [c]) c' post tl, .fin (exitKey k (anyW c'))) := by
  obtain ⟨m, hm, hms⟩ := cb_sep post tl
  have hlt : ¬ 15 < 0 + pre.length + 1 := by omega
  rw [trvWord, run_head .T x y, run_pre .T 0 pre _ (by omega), runQ_cons]
  simp only [stepQ, kind_sS, hlt, if_false, sS_a4, Bool.not_true, Bool.false_eq_true]
  rw [run_term _ c hz]
  simp only [cbSyms, List.cons_append, List.append_assoc, runQ_cons]
  simp only [stepQ, kind_sS, sS_a4, Bool.or_false, if_false, Nat.zero_add, hk, htdn,
    Bool.false_eq_true]
  rw [run_scan, hm, runQ_cons]
  simp only [stepQ, kind_sS, if_false, Bool.false_or, Bool.false_eq_true]
  rw [run_post _ m tl hms, run_post_tail _ tl htl]
  simp [trvWord, cbSyms_append, cbSyms, hm]

/-- **Binary decrement**: a counter of value `1 ≤ x < 2^w` decrements to the
counter of value `x - 1`, with no final borrow. -/
theorem decGo_ctrOf (pb : List Bool) (x : ℕ) (h1 : 1 ≤ x) (h2 : x < 2 ^ pb.length) :
    decGo true (ctrOf pb x) = (ctrOf pb (x - 1), false) := by
  induction pb generalizing x with
  | nil => simp at h2; omega
  | cons b pb ih =>
    simp only [List.length_cons, pow_succ] at h2
    rcases Nat.mod_two_eq_zero_or_one x with hx | hx
    · have hq : 1 ≤ x / 2 := by omega
      have hb : (x % 2 == 1) = false := by simp [hx]
      have e1 : ((x - 1) % 2 == 1) = true := by simp; omega
      have e2 : (x - 1) / 2 = x / 2 - 1 := by omega
      simp only [ctrOf, decGo, hb, Bool.not_false, Bool.and_self, if_true, e1, e2]
      rw [ih (x / 2) hq (by omega)]
    · have hb : (x % 2 == 1) = true := by simp [hx]
      have e1 : ((x - 1) % 2 == 1) = false := by simp; omega
      have e2 : (x - 1) / 2 = x / 2 := by omega
      have hrest : ∀ c : Ctr, decGo false c = (c, false) := by
        intro c
        induction c with
        | nil => rfl
        | cons y c ihc => obtain ⟨b', a'⟩ := y; simp [decGo, ihc]
      simp only [ctrOf, decGo, hb, Bool.not_true, Bool.and_false, if_true, e1, e2, hrest]

/-- **The decrement passes**: before pass `i < v` the leg is in mode `D` on
the word of value `v - i`, and pass `i` emits `contD` (`v - i - 1 ≠ 0`) or
`contT` (`= 0`), writing the word of value `v - i - 1`. -/
theorem leg_run (S : Stage) (v : ℕ) (hS : StageOK S v) :
    ∀ i, i ≤ v → legState S v i = (modeAt v i, S.word (v - i))
  | 0, _ => rfl
  | i + 1, h => by
    have ih := leg_run S v hS i (by omega)
    have hpass := dec_pass S.x S.y S.pre (ctrOf S.pb (v - i)) S.post S.tl hS.pre_lt
      (by rw [decGo_ctrOf _ _ (by omega) (lt_of_le_of_lt (by omega) hS.fits)])
      hS.tail
    rw [decGo_ctrOf _ _ (by omega) (lt_of_le_of_lt (by omega) hS.fits),
      anyW_ctrOf _ _ (lt_of_le_of_lt (by omega) hS.fits)] at hpass
    have hmi : modeAt v i = .D := by simp [modeAt]; omega
    simp only [legState, ih, hmi]
    rw [show (Stage.word S (v - i)) = trvWord S.x S.y S.pre (ctrOf S.pb (v - i)) S.post S.tl
      from rfl, hpass]
    simp only [finKey, Option.getD_some]
    refine Prod.ext ?_ ?_
    · by_cases h0 : v - i - 1 = 0
      · have : ¬ i + 1 < v := by omega
        simp [h0, keyMode, modeAt, this]
      · have : i + 1 < v := by omega
        simp [h0, keyMode, modeAt, this]
    · show trvWord _ _ _ _ _ _ = trvWord _ _ _ _ _ _
      rw [show v - i - 1 = v - (i + 1) by omega]

/-- **Keys of the decrement passes**: pass `i < v` emits `cont`, `contT`
exactly on the pass whose result is zero. -/
theorem leg_keys_cont (S : Stage) (v : ℕ) (hS : StageOK S v) (i : ℕ) (hi : i < v) :
    legKey S v i = some (if v - i - 1 ≠ 0 then .contD else .contT) := by
  rw [legKey, leg_run S v hS i hi.le]
  have hmi : modeAt v i = .D := by simp [modeAt, hi]
  have hpass := dec_pass S.x S.y S.pre (ctrOf S.pb (v - i)) S.post S.tl hS.pre_lt
    (by rw [decGo_ctrOf _ _ (by omega) (lt_of_le_of_lt (by omega) hS.fits)]) hS.tail
  rw [decGo_ctrOf _ _ (by omega) (lt_of_le_of_lt (by omega) hS.fits),
    anyW_ctrOf _ _ (lt_of_le_of_lt (by omega) hS.fits)] at hpass
  simp only [hmi]
  rw [show (Stage.word S (v - i)) = trvWord S.x S.y S.pre (ctrOf S.pb (v - i)) S.post S.tl
    from rfl, hpass]
  by_cases h0 : v - i - 1 = 0 <;> simp [finKey, h0]

/-- The zero counter of width `w`. -/
theorem anyW_ctrOf_zero (pb : List Bool) : anyW (ctrOf pb 0) = false := by
  induction pb with
  | nil => rfl
  | cons b pb ih => simp [ctrOf, anyW, ih]

/-- **The exit pass, next stage**: pass `v` emits `exitKey k (c' ≠ 0)` for
the stage's program key `k` and the next counter `c'`, and stars `c'`. -/
theorem leg_key_exit_move (S : Stage) (v : ℕ) (hS : StageOK S v) (k : PK) (c' : Ctr)
    (post' : List Ctr) (hpost : S.post = c' :: post')
    (hk : prog (S.pre.length + 1) = some k) (htdn : k.isTdn = false) :
    legKey S v v = some (exitKey k (anyW c')) ∧
      (runQ (.d (legState S v v).1 false) (legState S v v).2).1 =
        trvWord S.x S.y (S.pre ++ [ctrOf S.pb 0]) c' post' S.tl := by
  rw [legKey, leg_run S v hS v le_rfl]
  have hmv : modeAt v v = .T := by simp [modeAt]
  simp only [hmv, Nat.sub_self]
  rw [show (Stage.word S 0) = trvWord S.x S.y S.pre (ctrOf S.pb 0) S.post S.tl from rfl, hpost,
    term_pass_move _ _ _ _ _ _ _ k hS.pre_lt (anyW_ctrOf_zero _) hk htdn hS.tail]
  exact ⟨rfl, rfl⟩

theorem tRun_append (s : State) (l₁ l₂ : List Bool) :
    tRun s (l₁ ++ l₂) = ((tRun s l₁).1 ++ (tRun (tRun s l₁).2 l₂).1,
        (tRun (tRun s l₁).2 l₂).2) := by
  induction l₁ generalizing s with
  | nil => rfl
  | cons b l ih => simp [tRun, ih]

theorem stepQ_bad (s : Sym) : stepQ .bad s = (s, .bad) := rfl

theorem runQ_bad (l : List Sym) : (runQ .bad l).2 = .bad := by
  induction l with
  | nil => rfl
  | cons s l ih => simpa [runQ, stepQ_bad] using ih

/-- Under the codebook, the table simulates every non-failing structural run. -/
theorem tRun_sim (φ : Q → State)
    (hφ : ∀ (q : Q) (s : Sym), Reach q → (stepQ q s).2 ≠ .bad →
      tRun (φ q) s.bits = ((stepQ q s).1.bits, φ (stepQ q s).2)) :
    ∀ (l : List Sym) (q : Q), Reach q → (runQ q l).2 ≠ .bad →
      tRun (φ q) (symBits l) = (symBits (runQ q l).1, φ (runQ q l).2)
  | [], _, _, _ => rfl
  | s :: l, q, hq, hne => by
    have hs : (stepQ q s).2 ≠ .bad := by
      intro hb
      apply hne
      rw [runQ_cons]
      simp only
      rw [hb]
      exact runQ_bad l
    have ih := tRun_sim φ hφ l (stepQ q s).2 (Reach.next s hq hs)
      (by rw [runQ_cons] at hne; exact hne)
    simp only [symBits, List.flatMap_cons] at ih ⊢
    rw [tRun_append, hφ q s hq hs, ih, runQ_cons]
    rfl

/-- **One pass in the table**: under the codebook, if the structural pass in
mode `μ` on the word `l` ends with key `k`, the table started at the header
state `initial μ` on `1 · bits l` outputs `1 · bits` of the structural output
and ends at a final state of live key `k`. -/
theorem table_pass (hC : TrvCodebook) (μ : Mode) (l : List Sym) (k : Key)
    (hk : (runQ (.d μ false) l).2 = .fin k) :
    (tRun (initial μ) (true :: symBits l)).1 = true :: symBits (runQ (.d μ false) l).1 ∧
      finalKey (tRun (initial μ) (true :: symBits l)).2 = some (.live k) := by
  obtain ⟨φ, h0, h1, h2⟩ := hC
  have hsim := tRun_sim φ h1 l (.d μ false) (Reach.start μ) (by rw [hk]; simp)
  have e : tRun (initial μ) (true :: symBits l) =
      (true :: symBits (runQ (.d μ false) l).1, φ (.fin k)) := by
    simp only [tRun, (h0 μ).1, (h0 μ).2, hsim, hk]
  rw [e]
  exact ⟨rfl, h2 k⟩

/-- **The whole leg in the table** (modulo `TrvCodebook`): for a stage with
counter value `v`, the table's final key of pass `i < v` is `cont` (`contD`
while the decremented counter is nonzero, `contT` on the pass reaching zero),
and every pass writes the next pass's word. -/
theorem leg_keys_table (hC : TrvCodebook) (S : Stage) (v : ℕ) (hS : StageOK S v) (i : ℕ)
    (hi : i < v) :
    tableKey S v i = some (.live (if v - i - 1 ≠ 0 then .contD else .contT)) ∧
      (tRun (initial (legState S v i).1) (true :: symBits (legState S v i).2)).1 =
        true :: symBits (legState S v (i + 1)).2 := by
  have hk := leg_keys_cont S v hS i hi
  unfold legKey at hk
  have hfin : (runQ (.d (legState S v i).1 false) (legState S v i).2).2 =
      .fin (if v - i - 1 ≠ 0 then .contD else .contT) := by
    revert hk
    cases (runQ (.d (legState S v i).1 false) (legState S v i).2).2 <;> simp [finKey]
  obtain ⟨h1, h2⟩ := table_pass hC _ _ _ hfin
  exact ⟨h2, h1⟩

/-- **The exit pass in the table, next stage** (modulo `TrvCodebook`): the
key is `exitKey k (c' ≠ 0)` and the output word stars the next counter. -/
theorem leg_exit_move_table (hC : TrvCodebook) (S : Stage) (v : ℕ) (hS : StageOK S v)
    (k : PK) (c' : Ctr) (post' : List Ctr) (hpost : S.post = c' :: post')
    (hk : prog (S.pre.length + 1) = some k) (htdn : k.isTdn = false) :
    tableKey S v v = some (.live (exitKey k (anyW c'))) ∧
      (tRun (initial (legState S v v).1) (true :: symBits (legState S v v).2)).1 =
        true :: symBits (trvWord S.x S.y (S.pre ++ [ctrOf S.pb 0]) c' post' S.tl) := by
  obtain ⟨h, hw⟩ := leg_key_exit_move S v hS k c' post' hpost hk htdn
  unfold legKey at h
  have hfin : (runQ (.d (legState S v v).1 false) (legState S v v).2).2 =
      .fin (exitKey k (anyW c')) := by
    revert h
    cases (runQ (.d (legState S v v).1 false) (legState S v v).2).2 <;> simp [finKey]
  obtain ⟨h1, h2⟩ := table_pass hC _ _ _ hfin
  exact ⟨h2, by rw [h1, hw]⟩

end Tile.Construction.Travel.RouteOK



end

-- source: Tile.Construction.Return.Stock
section

set_option autoImplicit false

namespace Tile.Construction.Return.Generated

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

@[simp] theorem cellPos_two (c : Cell) : cellPos c 2 = c.2.2 := by simp [cellPos, pos]

end Tile.Construction.Return.Generated



end

-- source: Tile.Construction.Return.WinnerReturnForced
section

set_option autoImplicit false

namespace Tile.Construction.Return.WinnerReturnForced

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Return.Generated

theorem atE_cell (v : Cell) (e : Entry) : (atE v e).cell = addCell v e.cell := (rfl)

theorem atL_cells (v : Cell) (L : List Entry) :
    (atL v L).map Entry.cell = (L.map Entry.cell).map (addCell v) := by
  simp [atL, List.map_map, Function.comp_def, atE_cell]

theorem bAnchor_eq_aAnchor (m : ℕ) : bAnchor (m : ℤ) = aAnchor m 0 := by
  simp [aAnchor, bAnchor]

open Tile.Geometry.Segments (polyline)

theorem mem_famA (m : ℕ) (T : List Cell) (c : Cell) :
    ∀ k, c ∈ famA m T k ↔ ∃ i : ℕ, i < k ∧ ∃ t ∈ T, c = addCell (aAnchor m i) t
  | 0 => by simp [famA]
  | k + 1 => by
      rw [famA, List.mem_append, mem_famA m T c k, List.mem_map]
      constructor
      · rintro (⟨t, ht, rfl⟩ | ⟨i, hi, t, ht, rfl⟩)
        · exact ⟨k, by omega, t, ht, rfl⟩
        · exact ⟨i, by omega, t, ht, rfl⟩
      · rintro ⟨i, hi, t, ht, rfl⟩
        rcases Nat.lt_or_ge i k with h | h
        · exact Or.inr ⟨i, h, t, ht, rfl⟩
        · obtain rfl : i = k := by omega
          exact Or.inl ⟨t, ht, rfl⟩

theorem mem_famB (T : List Cell) (c : Cell) :
    ∀ k, c ∈ famB T k ↔ ∃ g : ℕ, g < k ∧ ∃ t ∈ T, c = addCell (bAnchor g) t
  | 0 => by simp [famB]
  | k + 1 => by
      rw [famB, List.mem_append, mem_famB T c k, List.mem_map]
      constructor
      · rintro (⟨t, ht, rfl⟩ | ⟨i, hi, t, ht, rfl⟩)
        · exact ⟨k, by omega, t, ht, rfl⟩
        · exact ⟨i, by omega, t, ht, rfl⟩
      · rintro ⟨i, hi, t, ht, rfl⟩
        rcases Nat.lt_or_ge i k with h | h
        · exact Or.inr ⟨i, h, t, ht, rfl⟩
        · obtain rfl : i = k := by omega
          exact Or.inl ⟨t, ht, rfl⟩

theorem aTail_cells (m : ℕ) :
    ∀ k, (aTail m k).map Entry.cell = famA m (aPeriod.map Entry.cell) k
  | 0 => rfl
  | k + 1 => by rw [aTail, List.map_append, atL_cells, aTail_cells m k]; rfl

theorem bTail_cells : ∀ k, (bTail k).map Entry.cell = famB (bPeriod.map Entry.cell) k
  | 0 => rfl
  | k + 1 => by rw [bTail, List.map_append, atL_cells, bTail_cells k]; rfl

theorem inA_single {m : ℕ} {T : List Cell} {a : ℤ} {c : Cell}
    (h : c ∈ T.map (addCell (aAnchor m a))) : InA m T (· = a) c := by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
  exact ⟨a, rfl, x, hx, rfl⟩

theorem inB_single {T : List Cell} {a : ℤ} {c : Cell}
    (h : c ∈ T.map (addCell (bAnchor a))) : InB T (· = a) c := by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
  exact ⟨a, rfl, x, hx, rfl⟩

theorem inA_fam {m : ℕ} {T : List Cell} {k : ℕ} {c : Cell} (h : c ∈ famA m T k) :
    InA m T (fun a => 0 ≤ a ∧ a < k) c := by
  obtain ⟨i, hi, t, ht, rfl⟩ := (mem_famA m T c k).mp h
  exact ⟨i, ⟨by omega, by omega⟩, t, ht, rfl⟩

theorem inB_fam {T : List Cell} {k : ℕ} {c : Cell} (h : c ∈ famB T k) :
    InB T (fun a => 0 ≤ a ∧ a < k) c := by
  obtain ⟨i, hi, t, ht, rfl⟩ := (mem_famB T c k).mp h
  exact ⟨i, ⟨by omega, by omega⟩, t, ht, rfl⟩

theorem walk_cells (n m : ℕ) :
    (walk n m ++ [cprimeIn]).map Entry.cell = cellsWA n m ++ cellsWB m := by
  have hb : addCell (bAnchor (m : ℤ)) = addCell (aAnchor m 0) := by rw [bAnchor_eq_aAnchor]
  simp only [walk, cellsWA, cellsWB, List.map_append, atL_cells, aTail_cells, bTail_cells,
    List.map_cons, List.map_nil, hCells, aPCells, astopCells, binCells,
    bPCells, bstopCells, List.append_assoc]
  rw [hb]

theorem mem_cellsWA {n m : ℕ} {c : Cell} (h : c ∈ cellsWA n m) :
    InA m hCells (· = n) c ∨ InA m aPCells (fun a => 0 ≤ a ∧ a < n) c ∨
      InA m astopCells (· = 0) c := by
  simp only [cellsWA, List.mem_append] at h
  rcases h with (h | h) | h
  · exact Or.inl (inA_single h)
  · exact Or.inr (Or.inl (inA_fam h))
  · exact Or.inr (Or.inr (inA_single h))

theorem inB_zero {T : List Cell} {c : Cell} (h : c ∈ T) : InB T (· = 0) c :=
  ⟨0, rfl, c, h, by simp [addCell, bAnchor]⟩

theorem mem_cellsWB {m : ℕ} {c : Cell} (h : c ∈ cellsWB m) :
    InB binCells (· = m) c ∨ InB bPCells (fun a => 0 ≤ a ∧ a < m) c ∨
      InB bstopCells (· = 0) c ∨ InB [cprimeIn.cell] (· = 0) c := by
  simp only [cellsWB, List.mem_append, List.mem_singleton] at h
  rcases h with ((h | h) | h) | h
  · exact Or.inl (inB_single h)
  · exact Or.inr (Or.inl (inB_fam h))
  · exact Or.inr (Or.inr (Or.inl (inB_zero h)))
  · exact Or.inr (Or.inr (Or.inr (inB_zero (by rw [h]; exact List.mem_singleton_self _))))

end Tile.Construction.Return.WinnerReturnForced



end

-- source: Tile.Construction.Chain.RetentionHome
section

set_option autoImplicit false

namespace Tile.Construction.Chain.RetentionHome

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Native.RetentionHome

open Tile.Construction.Model.Scale (Pt rot rot1)

section Interfaces

variable {SL TL : Type*} [DecidableEq SL] [DecidableEq TL] {n : ℕ}
  (S : System 3 SL)
  (R : Representation 3 2 (Tile.Construction.Model.Repr.blockScale n)
    (TileType 3 (GluePort SL)) (TileType 2 (GluePort TL)))
  (slice : SliceEmbedding 2 3) (tpl : PassTemplates n)

variable {S R slice tpl}

end Interfaces

/-- `c = 34h + 340`. -/
theorem scale_eq (n : ℕ) : (Tile.Construction.Model.Scale.scaleR5 n : ℤ) = 34 * hz n + 340 := by
  have hc := (Tile.Construction.Model.Scale.scaleR5_closed_form n).2.1
  unfold hz
  rw [hc]
  push_cast
  ring

end Tile.Construction.Chain.RetentionHome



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

/-- Every source segment lies at depth `z ≤ -3` or at height `y ≤ 12`, and at height
`y ≥ 1`. -/
theorem segLow_of_mem {ab : Pt × Pt} (h : ab ∈ waypoints.zip waypoints.tail) :
    (max (Tile.Geometry.Segments.firstStep ab.1 ab.2).2.2 ab.2.2.2 ≤ -3 ∨
      max (Tile.Geometry.Segments.firstStep ab.1 ab.2).2.1 ab.2.2.1 ≤ 12) ∧
      1 ≤ min (Tile.Geometry.Segments.firstStep ab.1 ab.2).2.1 ab.2.2.1 := by
  have h0 := profile_ok
  simp only [profile, Bool.and_eq_true, List.all_eq_true] at h0
  have hs := h0.1 ab h
  simp only [segBounds, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hs
  exact hs.2

end Tile.Construction.Prefix.Backwrite



end

-- source: Tile.Construction.Chain.RetentionCommit
section

set_option autoImplicit false

namespace Tile.Construction.Chain.RetentionCommit

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Native.RetentionHome

open Tile.Construction.Chain.RetentionHome

open Tile.Construction.Model.Scale (Pt rot rot1)

/-- `c = 2H`. -/
theorem scale_eq_two_half (n : ℕ) :
    (Tile.Construction.Model.Scale.scaleR5 n : ℤ) = 2 *
        Tile.Construction.Model.Repr.halfScale n := by
  rw [scale_eq, halfScale_eq]; ring

theorem ediv_block (c H b x : ℤ) (hc : c = 2 * H) (h0 : -H ≤ x) (h1 : x < H) :
    (c * b + H + x) / c = b := by
  have hpos : 0 < c := by omega
  rw [show c * b + H + x = (H + x) + b * c by ring,
    Int.add_mul_ediv_right _ _ (ne_of_gt hpos),
    Int.ediv_eq_zero_of_lt (by omega) (by omega), zero_add]

theorem scaleInt_eq (n : ℕ) :
    scaleInt (Tile.Construction.Model.Repr.blockScale n) =
        (Tile.Construction.Model.Scale.scaleR5 n : ℤ) := rfl

/-- A centred offset in the cube stays in its block. -/
theorem blockIndex_at (n : ℕ) (q : Position 3) {w : Pt}
    (h : InCube (Tile.Construction.Model.Repr.halfScale n) w) :
    blockIndex (Tile.Construction.Model.Repr.blockScale n) (at_ n q w) = q := by
  have hc := scale_eq_two_half n
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  funext k
  change (scaleInt (Tile.Construction.Model.Repr.blockScale n) * q k +
      Tile.Construction.Model.Repr.halfScale n + vec w k) /
    scaleInt (Tile.Construction.Model.Repr.blockScale n) = q k
  rw [scaleInt_eq]
  fin_cases k
  · exact ediv_block _ _ _ _ hc h1 h2
  · exact ediv_block _ _ _ _ hc h3 h4
  · exact ediv_block _ _ _ _ hc h5 h6

end Tile.Construction.Chain.RetentionCommit



end

-- source: Tile.Construction.Prefix.PathGeometry
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.PathGeometry

open Tile.Construction.Prefix.NativeReturn (Pt)

open Tile.Construction.Prefix.Guide (axisSegment polyline)

/-- Source interpolation stays in the endpoint box. -/
theorem axisSegment_inBox (a b q : Pt) (hq : q ∈ axisSegment a b) : InBox a b q :=
  Tile.Geometry.Segments.axisSegment_inBox a b q hq

end Tile.Construction.Prefix.PathGeometry



end

-- source: Tile.Construction.Chain.RetentionSeedLayout
section

set_option autoImplicit false

namespace Tile.Construction.Chain.RetentionSeedLayout

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Native.RetentionHome

open Tile.Construction.Chain.RetentionHome Tile.Construction.Chain.RetentionCommit

open Tile.ATAM.R5Service

open Tile.Construction.Model.Scale (Pt)

/-- `H ≥ 32L + 671`, from `c ≥ 64L + 1342` (`scaleR5_closed_form`). -/
theorem half_ge_width (n : ℕ) : 32 * Lz n + 671 ≤ Tile.Construction.Model.Repr.halfScale n := by
  have h3 := (Tile.Construction.Model.Scale.scaleR5_closed_form n).2.2.1
  have hc := scale_eq_two_half n
  unfold Lz
  omega

variable {SL : Type} [DecidableEq SL]

end Tile.Construction.Chain.RetentionSeedLayout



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

-- source: Tile.Construction.Prefix.StationCellBounds
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.StationCellBounds

open Tile.Geometry Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.SemanticGeometry

open Tile.Construction.Prefix.NativeReturn (Pt)

open Tile.Construction.Prefix.PathGeometry (firstStep axisSegment_inHalfBox polyline_drop_one_eq_pairSegments)

theorem fits_pos {x y z : ℤ} (h : Fits x y z) : CellFits (pos x y z) := h

theorem fits_northShift {y a b c : ℤ} (h : Fits a (b + if y ≤ b then 1 else 0) c) :
    CellFits (Tile.Construction.Prefix.StationShift.northShift y (pos a b c)) := h

theorem fits_point {q : Pt} (h : Fits q.1 q.2.1 q.2.2) : CellFits (pos q.1 q.2.1 q.2.2) :=
  fits_pos h

theorem allFits_append {A B : List (Position 3)} (hA : AllFits A) (hB : AllFits B) :
    AllFits (A ++ B) := by
  intro u hu
  rcases List.mem_append.mp hu with hu | hu
  · exact hA u hu
  · exact hB u hu

theorem allFits_ite {c : Prop} [Decidable c] {A : List (Position 3)} (hA : AllFits A) :
    AllFits (if c then A else []) := by
  split
  · exact hA
  · intro u hu
    simp at hu

theorem allFits_singleton {u : Position 3} (h : CellFits u) : AllFits [u] := by
  intro v hv
  rw [List.mem_singleton] at hv
  subst hv
  exact h

/-- A cell of a half-open source segment fits when the box from its first step to its end does. -/
theorem fits_of_segment {a b q : Pt} (hq : q ∈ Tile.Construction.Prefix.Guide.axisSegment a b)
    (h : boxFitsB (firstStep a b) b = true) : Fits q.1 q.2.1 q.2.2 := by
  have hr := axisSegment_inHalfBox a b q hq
  simp only [Tile.Construction.Prefix.PathGeometry.InBox, Tile.Geometry.Segments.InBox] at hr
  simp only [boxFitsB, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  generalize firstStep a b = f at hr h
  obtain ⟨hx0, hx1, hy0, hy1, hz0, hz1⟩ := hr
  obtain ⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  unfold Fits
  refine ⟨by omega, by omega, by omega, fun ha hb => ?_, fun ha => ?_, fun ha hb hc hd => ?_, ?_⟩
  · rcases h3 with (h3 | h3) | ⟨h3, h3'⟩ <;> omega
  · rcases h4 with h4 | h4 <;> omega
  · rcases h5 with (((h5 | h5) | h5) | h5) | ⟨⟨h5, h5'⟩, h5''⟩ <;> omega
  · rintro ⟨hy, hz⟩
    rcases h6 with ((h6 | h6) | h6) | h6 <;> omega

/-- The guide cells after LO are the half-open segments of its source corners. -/
theorem guide_points_fit (q : Pt) (hq : q ∈ Tile.Construction.Prefix.Guide.guidePoints) :
    Fits q.1 q.2.1 q.2.2 := by
  have hb : ∀ ab ∈ Tile.Construction.Prefix.PathGeometry.guideCorners.zip
      Tile.Construction.Prefix.PathGeometry.guideCorners.tail, boxFitsB (firstStep ab.1 ab.2) ab.2 =
          true := by
    decide
  have hg : Tile.Construction.Prefix.Guide.guidePoints = (7, 1, 0) ::
      Tile.Construction.Prefix.Guide.guidePoints.drop 1 := rfl
  rw [hg, List.mem_cons] at hq
  rcases hq with rfl | hq
  · change Fits 7 1 0
    unfold Fits
    omega
  · have hd : Tile.Construction.Prefix.Guide.guidePoints.drop 1 =
        (Tile.Construction.Prefix.PathGeometry.guideCorners.zip
          Tile.Construction.Prefix.PathGeometry.guideCorners.tail).flatMap
            (fun ab => Tile.Construction.Prefix.Guide.axisSegment ab.1 ab.2) :=
      polyline_drop_one_eq_pairSegments Tile.Construction.Prefix.PathGeometry.guideCorners
    rw [hd] at hq
    obtain ⟨ab, hab, hq⟩ := List.mem_flatMap.mp hq
    exact fits_of_segment hq (hb ab hab)

/-- The marker cells are the half-open segments of its source corners after LO. -/
theorem marker_points_fit (q : Pt) (hq : q ∈ Tile.Construction.Prefix.Tail.markerPoints) :
    Fits q.1 q.2.1 q.2.2 := by
  have hb : ∀ ab ∈ Tile.Construction.Prefix.PathGeometry.markerCorners.zip
      Tile.Construction.Prefix.PathGeometry.markerCorners.tail,
      boxFitsB (firstStep ab.1 ab.2) ab.2 = true := by
    decide
  have hm : Tile.Construction.Prefix.Tail.markerPoints =
      (Tile.Construction.Prefix.PathGeometry.markerCorners.zip
        Tile.Construction.Prefix.PathGeometry.markerCorners.tail).flatMap
          (fun ab => Tile.Construction.Prefix.Guide.axisSegment ab.1 ab.2) := by
    rw [← polyline_drop_one_eq_pairSegments]
    rfl
  rw [hm] at hq
  obtain ⟨ab, hab, hq⟩ := List.mem_flatMap.mp hq
  exact fits_of_segment hq (hb ab hab)

/-- The eight BACKWRITE pieces are the half-open segments of the 79 source waypoints. -/
theorem backwrite_segments :
    Tile.Construction.Prefix.Backwrite.backwritePoints =
      (Tile.Construction.Prefix.Backwrite.waypoints.zip
          Tile.Construction.Prefix.Backwrite.waypoints.tail).flatMap
        (fun ab => Tile.Construction.Prefix.Guide.axisSegment ab.1 ab.2) := by
  unfold Tile.Construction.Prefix.Backwrite.backwritePoints
  simp only [Tile.Construction.Prefix.Backwrite.part0, Tile.Construction.Prefix.Backwrite.part1,
    Tile.Construction.Prefix.Backwrite.part2, Tile.Construction.Prefix.Backwrite.part3,
    Tile.Construction.Prefix.Backwrite.part4, Tile.Construction.Prefix.Backwrite.part5,
    Tile.Construction.Prefix.Backwrite.part6, Tile.Construction.Prefix.Backwrite.part7,
    Tile.Construction.Prefix.Backwrite.part, polyline_drop_one_eq_pairSegments]
  simp only [← List.flatMap_append]
  congr 1

/-- The BACKWRITE cells fit, by the bounds of the source segments. -/
theorem backwrite_points_fit (q : Pt)
    (hq : q ∈ Tile.Construction.Prefix.Backwrite.backwritePoints) :
    Fits q.1 q.2.1 q.2.2 := by
  rw [backwrite_segments] at hq
  obtain ⟨ab, hab, hq⟩ := List.mem_flatMap.mp hq
  have hr := axisSegment_inHalfBox ab.1 ab.2 q hq
  simp only [Tile.Construction.Prefix.PathGeometry.InBox, Tile.Geometry.Segments.InBox,
    Tile.Construction.Prefix.PathGeometry.firstStep] at hr
  obtain ⟨hneg, -, hy25, -, -⟩ := Tile.Construction.Prefix.Backwrite.segBounds_of_mem hab
  obtain ⟨hlow, hy1⟩ := Tile.Construction.Prefix.Backwrite.segLow_of_mem hab
  generalize Tile.Geometry.Segments.firstStep ab.1 ab.2 = f at hr hneg hy25 hlow hy1
  obtain ⟨hx0, hx1, hy0, hy1', hz0, hz1⟩ := hr
  unfold Fits
  rcases hlow with hl | hl <;> omega

theorem reader_fits (b : Bool) :
    AllFits (([.lu, .ln, .pb, .bl, .en, .branch, .branchBack, .branchLow] :
      List Tile.Construction.Prefix.PrefixStructuralReader.Role).map
          (Tile.Construction.Prefix.PrefixStructuralReader.readerPos b)) := by
  intro u hu
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hu
  cases b <;>
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [Tile.Construction.Prefix.PrefixStructuralReader.readerPos,
        Tile.Construction.Prefix.PrefixStructuralReader.branchY, Bool.false_eq_true,
      ↓reduceIte] <;>
    exact fits_pos (by unfold Fits; omega)

/-- A native store cell after the north shift. -/
theorem rawStore_fits (b w : Bool) (q : Position 3)
    (hq : q ∈ Tile.Construction.Passes.Lift.SemanticGeometry.rawStore b w) :
    CellFits (Tile.Construction.Prefix.StationShift.northShift
        (Tile.Construction.Prefix.Store.sourceStoreY w) q) := by
  simp only [Tile.Construction.Passes.Lift.SemanticGeometry.rawStore, List.mem_append,
      List.mem_cons, List.mem_map,
    List.mem_finRange, true_and, List.not_mem_nil, or_false] at hq
  rcases hq with ((rfl | rfl | rfl | rfl) | ⟨i, rfl⟩) | (rfl | rfl | rfl | rfl | rfl | rfl)
  all_goals apply fits_northShift
  · cases b <;> cases w <;>
      simp only [Tile.Construction.Prefix.Store.sourceStoreY,
          Tile.Construction.Prefix.Store.sourceStartY,
        Bool.false_eq_true, ↓reduceIte] <;> unfold Fits <;> omega
  · cases b <;> cases w <;>
      simp only [Tile.Construction.Prefix.Store.sourceStoreY,
          Tile.Construction.Prefix.Store.sourceStartY,
        Bool.false_eq_true, ↓reduceIte] <;> unfold Fits <;> omega
  · cases b <;> cases w <;>
      simp only [Tile.Construction.Prefix.Store.sourceStoreY,
          Tile.Construction.Prefix.Store.sourceStartY,
        Bool.false_eq_true, ↓reduceIte] <;> unfold Fits <;> omega
  · cases b <;> cases w <;>
      simp only [Tile.Construction.Prefix.Store.sourceStoreY,
          Tile.Construction.Prefix.Store.sourceStartY,
        Bool.false_eq_true, ↓reduceIte] <;> unfold Fits <;> omega
  · have hi := i.isLt
    cases b <;> cases w <;>
      simp only [Tile.Construction.Prefix.Store.sourceStoreY,
          Tile.Construction.Prefix.Store.sourceStartY,
        Tile.Construction.Prefix.Store.northRunCount, Bool.false_eq_true, ↓reduceIte] at hi ⊢ <;>
      unfold Fits <;> (try split_ifs) <;> omega
  all_goals
    cases w <;>
      simp only [Tile.Construction.Prefix.Store.sourceStoreY, Bool.false_eq_true, ↓reduceIte] <;>
      unfold Fits <;> omega

theorem store_fits (b w : Bool) : AllFits (Tile.Construction.Passes.Lift.SemanticGeometry.store b
    w) := by
  intro u hu
  simp only [Tile.Construction.Passes.Lift.SemanticGeometry.store, List.mem_flatMap] at hu
  obtain ⟨q, hq, hu⟩ := hu
  have hraw := rawStore_fits b w q hq
  split at hu
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl
    · apply fits_pos
      cases w <;>
        simp only [Tile.Construction.Prefix.Store.sourceStoreY, Bool.false_eq_true, ↓reduceIte] <;>
        unfold Fits <;> omega
    · exact hraw
  · simp only [List.mem_singleton] at hu
    subst hu
    exact hraw

/-- An entry of a run `List.range n` read as integers lies in `[0, n)`. -/
theorem castRange_bound {n : ℕ} {k : ℤ} (h : k ∈ ((List.range n : List ℕ) : List ℤ)) :
    0 ≤ k ∧ k < n := by
  simp only [List.mem_flatMap, List.bind_eq_flatMap, List.pure_def, List.mem_singleton,
    List.mem_range] at h
  obtain ⟨a, ha, rfl⟩ := h
  omega

/-- A point of the odd native return. -/
theorem oddReturn_fits (w : Bool) (q : Pt)
    (hq : q ∈ Tile.Construction.Prefix.NativeReturn.oddReturnPoints w) :
    Fits q.1 (q.2.1 + if Tile.Construction.Prefix.Store.sourceStoreY w ≤ q.2.1 then 1 else 0)
        q.2.2 := by
  have hY : Tile.Construction.Prefix.Store.sourceStoreY w = 16 ∨
      Tile.Construction.Prefix.Store.sourceStoreY w = 18 := by
    cases w
    · exact Or.inr rfl
    · exact Or.inl rfl
  unfold Tile.Construction.Prefix.NativeReturn.oddReturnPoints at hq
  generalize Tile.Construction.Prefix.Store.sourceStoreY w = Y at hq hY ⊢
  simp only [List.mem_append] at hq
  rcases hq with (((hq | hq) | hq) | hq) | hq
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> dsimp only <;> unfold Fits <;> split_ifs <;>
      omega
  · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hq
    have hk := castRange_bound hk
    dsimp only
    unfold Fits
    split_ifs <;> omega
  · simp only [List.mem_singleton] at hq
    subst hq
    dsimp only
    unfold Fits
    split_ifs <;> omega
  · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hq
    have hk := castRange_bound hk
    dsimp only
    unfold Fits
    split_ifs <;> omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> dsimp only <;> unfold Fits <;> split_ifs <;> omega

theorem returning_fits (w : Bool) :
    AllFits (Tile.Construction.Passes.Lift.SemanticGeometry.returning w) := by
  intro u hu
  simp only [Tile.Construction.Passes.Lift.SemanticGeometry.returning, List.mem_flatMap,
      List.mem_finRange, true_and] at hu
  obtain ⟨i, hu⟩ := hu
  have hq : Tile.Construction.Prefix.NativeReturn.returnPoint true w i ∈
      Tile.Construction.Prefix.NativeReturn.oddReturnPoints w :=
    List.getElem_mem i.isLt
  have hfit := oddReturn_fits w _ hq
  split at hu
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl
    · exact fits_northShift hfit
    · apply fits_pos
      cases w <;>
        simp only [Tile.Construction.Prefix.Store.sourceStoreY, Bool.false_eq_true, ↓reduceIte] <;>
        unfold Fits <;> omega
  · simp only [List.mem_singleton] at hu
    subst hu
    exact fits_northShift hfit

/-- A point of the double store at height `y`. -/
theorem double_point (y : ℤ) (q : Pt) (hq : q ∈ Tile.Construction.Prefix.Tail.doublePoints y) :
    2 ≤ q.1 ∧ q.1 ≤ 4 ∧ q.2.1 = y ∧ -14 ≤ q.2.2 ∧ q.2.2 ≤ -1 := by
  simp only [Tile.Construction.Prefix.Tail.doublePoints, List.mem_append, List.mem_cons,
      List.mem_map,
    List.mem_range, List.not_mem_nil, or_false] at hq
  rcases hq with ((((⟨k, hk, rfl⟩ | (rfl | rfl)) | ⟨k, hk, rfl⟩) | rfl) | ⟨k, hk, rfl⟩) <;>
    dsimp only <;> refine ⟨?_, ?_, rfl, ?_, ?_⟩ <;> omega

theorem double_fits (w : Bool) : AllFits (Tile.Construction.Passes.Lift.SemanticGeometry.double
    w) := by
  intro u hu
  simp only [Tile.Construction.Passes.Lift.SemanticGeometry.double, List.mem_map, List.mem_finRange,
      true_and] at hu
  obtain ⟨i, rfl⟩ := hu
  have hq : Tile.Construction.Prefix.Tail.doublePoint
      (Tile.Construction.Prefix.Store.sourceStoreY w + 1) i ∈
      Tile.Construction.Prefix.Tail.doublePoints (Tile.Construction.Prefix.Store.sourceStoreY w +
          1) :=
    List.getElem_mem _
  obtain ⟨h1, h2, h3, h4, h5⟩ := double_point _ _ hq
  apply fits_point
  have hY : Tile.Construction.Prefix.Store.sourceStoreY w = 16 ∨
      Tile.Construction.Prefix.Store.sourceStoreY w = 18 := by
    cases w
    · exact Or.inr rfl
    · exact Or.inl rfl
  generalize Tile.Construction.Prefix.Tail.doublePoint
      (Tile.Construction.Prefix.Store.sourceStoreY w + 1) i = q
    at h1 h2 h3 h4 h5 ⊢
  generalize Tile.Construction.Prefix.Store.sourceStoreY w = Y at h3 hY
  unfold Fits
  omega

theorem marker_fits : AllFits Tile.Construction.Passes.Lift.SemanticGeometry.marker := by
  intro u hu
  simp only [Tile.Construction.Passes.Lift.SemanticGeometry.marker, List.mem_map, List.mem_finRange,
      true_and] at hu
  obtain ⟨i, rfl⟩ := hu
  exact fits_point (marker_points_fit _ (List.getElem_mem _))

theorem backwrite_fits : AllFits Tile.Construction.Passes.Lift.SemanticGeometry.backwrite := by
  intro u hu
  simp only [Tile.Construction.Passes.Lift.SemanticGeometry.backwrite, List.mem_map,
      List.mem_finRange, true_and] at hu
  obtain ⟨i, rfl⟩ := hu
  exact fits_point (backwrite_points_fit _ (List.getElem_mem _))

theorem guide_fits : AllFits Tile.Construction.Passes.Lift.SemanticGeometry.guide := by
  intro u hu
  simp only [Tile.Construction.Passes.Lift.SemanticGeometry.guide, List.mem_map, List.mem_finRange,
      true_and] at hu
  obtain ⟨i, rfl⟩ := hu
  exact fits_point (guide_points_fit _ (List.getElem_mem _))

/-- **Every cell of an odd station fits.** -/
theorem positions_fits (b w tail trigger : Bool) :
    AllFits (Tile.Construction.Passes.Lift.SemanticGeometry.positions b w tail trigger) := by
  unfold Tile.Construction.Passes.Lift.SemanticGeometry.positions
  refine allFits_append (allFits_append (allFits_append (allFits_append (allFits_append
    (allFits_append (allFits_append (allFits_append (reader_fits b) (store_fits b w))
    (allFits_ite (double_fits w))) (returning_fits w)) (allFits_singleton ?_))
    (allFits_ite marker_fits)) (allFits_ite backwrite_fits)) guide_fits)
    (allFits_singleton (fits_pos (by unfold Fits; omega)))
  apply fits_northShift
  cases w <;>
    simp only [Tile.Construction.Prefix.Store.sourceStoreY, Bool.false_eq_true, ↓reduceIte] <;>
    unfold Fits <;> omega

/-- **Every cell of the seven odd station geometries fits.** -/
theorem qgeom_fits {g : ℕ} (hg : g < 7) : AllFits (Q6serGen.qgeom g) := by
  have h7 : g = 0 ∨ g = 1 ∨ g = 2 ∨ g = 3 ∨ g = 4 ∨ g = 5 ∨ g = 6 := by omega
  rcases h7 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h : Tile.Construction.Passes.Lift.SemanticGeometry.positions false false false false =
        Q6serGen.qgeom 0 := ordinary_geometry false false
    rw [← h]; exact positions_fits _ _ _ _
  · have h : Tile.Construction.Passes.Lift.SemanticGeometry.positions true true false false =
        Q6serGen.qgeom 1 := ordinary_geometry true true
    rw [← h]; exact positions_fits _ _ _ _
  · have h : Tile.Construction.Passes.Lift.SemanticGeometry.positions true false false false =
        Q6serGen.qgeom 2 := ordinary_geometry true false
    rw [← h]; exact positions_fits _ _ _ _
  · have h : Tile.Construction.Passes.Lift.SemanticGeometry.positions false true false false =
        Q6serGen.qgeom 3 := ordinary_geometry false true
    rw [← h]; exact positions_fits _ _ _ _
  · rw [← trigger_geometry]; exact positions_fits _ _ _ _
  · have h : Tile.Construction.Passes.Lift.SemanticGeometry.positions false false true false =
        Q6serGen.qgeom 5 := tail_geometry false
    rw [← h]; exact positions_fits _ _ _ _
  · have h : Tile.Construction.Passes.Lift.SemanticGeometry.positions true true true false =
        Q6serGen.qgeom 6 := tail_geometry true
    rw [← h]; exact positions_fits _ _ _ _

/-- The coordinate facts of a cell of an odd station geometry. -/
theorem qgeom_cell {g : ℕ} (hg : g < 7) {u : Position 3} (hu : u ∈ Q6serGen.qgeom g) :
    Fits (u 0) (u 1) (u 2) :=
  qgeom_fits hg u hu

end Tile.Construction.Prefix.StationCellBounds



end

-- source: Tile.Construction.Probe.ScheduleIdxKeys
section

set_option autoImplicit false

namespace Tile.Construction.Probe.ScheduleIdx

open Tile.Geometry Tile.Construction.Prefix.Q6serGen

theorem pgeom_key (g : Nat) : (pgeom g).map keyPos = pgeomK g := rfl

end Tile.Construction.Probe.ScheduleIdx



end

-- source: Tile.Construction.Prefix.GeometrySegments
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.Q6serGen

open Tile.Geometry Tile.Checker.TreeStock

open Tile.Construction.Prefix.PathGeometry

open Tile.Construction.Prefix.Guide (axisSegment)

/-- The source waypoints lie in the slab: at most 31 waypoints per flag triple. -/
theorem probeCorners_slab (p b w : Bool) :
    ∀ q ∈ probeCorners p b w, InProbeSlab q := by
  cases p <;> cases b <;> cases w <;> decide +kernel

/-- The slab is a box, so it contains every source segment between two of its
points. -/
theorem InProbeSlab.of_axisSegment {a b q : ProbePoint}
    (ha : InProbeSlab a) (hb : InProbeSlab b) (hq : q ∈ axisSegment a b) :
    InProbeSlab q := by
  obtain ⟨hx1, hx2, hy1, hy2, hz1, hz2⟩ := axisSegment_inBox a b q hq
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := ha
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hb
  exact ⟨(le_min a1 b1).trans hx1, hx2.trans (max_le a2 b2),
    (le_min a3 b3).trans hy1, hy2.trans (max_le a4 b4),
    (le_min a5 b5).trans hz1, hz2.trans (max_le a6 b6)⟩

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

/-- Every cell of every station geometry lies in the slab. -/
theorem pgeom_slab {g : Nat} {q : Position 3} (hq : q ∈ pgeom g) :
    -1 ≤ q 0 ∧ q 0 ≤ 31 ∧ -1 ≤ q 1 ∧ q 1 ≤ 20 ∧ 0 ≤ q 2 ∧ q 2 ≤ 7 := by
  obtain ⟨p, b, w, hq⟩ := pgeom_mem_shape hq
  rw [pgeom_shape_segments] at hq
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq
  obtain ⟨⟨a, c⟩, hac, hr⟩ := List.mem_flatMap.mp hr
  have hpair := List.of_mem_zip hac
  have hslab : InProbeSlab r :=
    InProbeSlab.of_axisSegment (probeCorners_slab p b w a hpair.1)
      (probeCorners_slab p b w c (List.mem_of_mem_tail hpair.2)) hr
  exact hslab

end Tile.Construction.Prefix.Q6serGen



end

-- source: Tile.Construction.Prefix.ResetSegments
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.Q6serGen

open Tile.Construction.Prefix.PathGeometry

open Tile.Construction.Prefix.Guide (axisSegment polyline)

open Tile.Construction.Prefix.NativeReturn (Pt)

theorem ResetBox.of_axisSegment {x0 x1 y0 y1 z0 z1 : Int} {a b q : Pt}
    (ha : ResetBox x0 x1 y0 y1 z0 z1 a) (hb : ResetBox x0 x1 y0 y1 z0 z1 b)
    (hq : q ∈ axisSegment a b) : ResetBox x0 x1 y0 y1 z0 z1 q := by
  obtain ⟨hx1, hx2, hy1, hy2, hz1, hz2⟩ := axisSegment_inBox a b q hq
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := ha
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hb
  exact ⟨(le_min a1 b1).trans hx1, hx2.trans (max_le a2 b2),
    (le_min a3 b3).trans hy1, hy2.trans (max_le a4 b4),
    (le_min a5 b5).trans hz1, hz2.trans (max_le a6 b6)⟩

theorem polyline_take_one (ps : List Pt) : (polyline ps).take 1 = ps.take 1 := by
  rcases ps with _ | ⟨a, _ | ⟨b, rest⟩⟩ <;> rfl

/-- A polyline stays in any box holding its waypoints. -/
theorem resetPolyline_box {x0 x1 y0 y1 z0 z1 : Int} {ps : List Pt}
    (h : ∀ c ∈ ps, ResetBox x0 x1 y0 y1 z0 z1 c) :
    ∀ q ∈ polyline ps, ResetBox x0 x1 y0 y1 z0 z1 q := by
  intro q hq
  have hq' : q ∈ (polyline ps).take 1 ++ (polyline ps).drop 1 := by
    rw [List.take_append_drop]; exact hq
  rw [polyline_take_one, polyline_drop_one_eq_pairSegments] at hq'
  rcases List.mem_append.mp hq' with hq | hq
  · exact h q (List.mem_of_mem_take hq)
  · obtain ⟨⟨a, b⟩, hab, hq⟩ := List.mem_flatMap.mp hq
    have hp := List.of_mem_zip hab
    exact ResetBox.of_axisSegment (h a hp.1) (h b (List.mem_of_mem_tail hp.2)) hq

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

theorem tail_points_box : ∀ q ∈ Tile.Construction.Prefix.Stitch.points .tail,
    ResetBox 0 1 2 8 0 5 q := by
  intro q hq
  simp only [Tile.Construction.Prefix.Stitch.points, Tile.Construction.Prefix.Stitch.tailCorners]
      at hq
  exact resetPolyline_box (by decide) q (List.mem_of_mem_dropLast hq)

theorem lowerFirst_points_box :
    ∀ q ∈ Tile.Construction.Prefix.Stitch.points .lowerFirst, ResetBox (-1) 1 8 19 (-1) 9 q := by
  intro q hq
  simp only [Tile.Construction.Prefix.Stitch.points,
      Tile.Construction.Prefix.Stitch.lowerFirstCorners] at hq
  exact resetPolyline_box (by decide) q hq

theorem lowerMiddle_points_box :
    ∀ q ∈ Tile.Construction.Prefix.Stitch.points .lowerMiddle, ResetBox (-1) 1 8 19 (-1) 9 q := by
  intro q hq
  simp only [Tile.Construction.Prefix.Stitch.points,
      Tile.Construction.Prefix.Stitch.lowerMiddleCorners] at hq
  exact resetPolyline_box (by decide) q hq

theorem west_points_box :
    ∀ q ∈ Tile.Construction.Prefix.Stitch.points .west, ResetBox (-31) (-2) 8 8 5 5 q := by
  intro q hq
  simp only [Tile.Construction.Prefix.Stitch.points] at hq
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hq
  have hk' := List.mem_range.mp hk
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only <;> omega

theorem head_points_box :
    ∀ q ∈ Tile.Construction.Prefix.ProbeResetLN.points .head, ResetBox (-2) 2 8 25 (-1) 11 q := by
  intro q hq
  simp only [Tile.Construction.Prefix.ProbeResetLN.points,
      Tile.Construction.Prefix.Stitch.headCorners] at hq
  exact resetPolyline_box (by decide) q hq

theorem resetTail_cells {p : Parity} {e : Int × Int × Int × Nat} (he : e ∈ resetTail p) :
    31 ≤ e.1 ∧ e.1 ≤ 32 ∧ 2 ≤ e.2.1 ∧ e.2.1 ≤ 8 ∧ 0 ≤ e.2.2.1 ∧ e.2.2.1 ≤ 5 := by
  have hk : resetEntryPt e ∈ (resetTail p).map resetEntryPt := List.mem_map_of_mem he
  rw [resetTail_points, List.mem_append] at hk
  rcases hk with hk | hk
  · obtain ⟨q, hq, hqe⟩ := List.mem_map.mp hk
    have hb := (tail_points_box q hq).resetShift 31
    rw [hqe] at hb
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hb
    dsimp only [resetEntryPt] at h1 h2 h3 h4 h5 h6
    exact ⟨by omega, by omega, h3, h4, h5, h6⟩
  · have hfork : resetEntryPt e = (31, 8, 5) := List.mem_singleton.mp hk
    have h1 : e.1 = 31 := congrArg Prod.fst hfork
    have h2 : e.2.1 = 8 := congrArg (fun r : Pt => r.2.1) hfork
    have h3 : e.2.2.1 = 5 := congrArg (fun r : Pt => r.2.2) hfork
    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩

theorem resetLower_cells {p : Parity} {s : Bool} {e : Int × Int × Int × Nat}
    (he : e ∈ (if s then resetLowerFirst p else resetLowerMid p)) :
    30 ≤ e.1 ∧ e.1 ≤ 32 ∧ 8 ≤ e.2.1 ∧ e.2.1 ≤ 19 ∧ -1 ≤ e.2.2.1 ∧ e.2.2.1 ≤ 9 := by
  cases s
  · obtain ⟨h1, h2, h3, h4, h5, h6⟩ :=
      entry_box_of_points (resetLowerMid_points p) lowerMiddle_points_box he
    dsimp only [resetEntryPt] at h1 h2 h3 h4 h5 h6
    exact ⟨by omega, by omega, h3, h4, h5, h6⟩
  · obtain ⟨h1, h2, h3, h4, h5, h6⟩ :=
      entry_box_of_points (resetLowerFirst_points p) lowerFirst_points_box he
    dsimp only [resetEntryPt] at h1 h2 h3 h4 h5 h6
    exact ⟨by omega, by omega, h3, h4, h5, h6⟩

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

theorem resetHead_cells {p : Parity} {e : Int × Int × Int × Nat} (he : e ∈ resetHead p) :
    -3 ≤ e.1 ∧ e.1 ≤ 1 ∧ 8 ≤ e.2.1 ∧ e.2.1 ≤ 25 ∧ -1 ≤ e.2.2.1 ∧ e.2.2.1 ≤ 11 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := entry_box_of_points (resetHead_points p) head_points_box he
  dsimp only [resetEntryPt] at h1 h2 h3 h4 h5 h6
  exact ⟨by omega, by omega, h3, h4, h5, h6⟩

end Tile.Construction.Prefix.Q6serGen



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

section Pieces

variable {p0 : Parity} {w : List Bool} {g : ℕ} {c : Position 3}

end Pieces

section Rounds

variable {p0 : Parity} {w : List Bool} {g : ℕ} {c : Position 3}

variable (hw : w.head? = some true) (hL : 2 ≤ w.length)

include hw hL

omit hw hL in
/-- **The pass count**: the stage's passes are `0, …, p_{L-1}`, with
`p_{L-1} = ⌈32(L - 1)/17⌉ = ⌊(32(L - 1) + 16)/17⌋`. -/
theorem lastPass_eq : lastPass w = (32 * (w.length - 1) + 16) / 17 := rfl

omit hw hL in
/-- The pass count agrees with `Tile.Construction.Chain.Footprint.dlyLast` whenever the word has the
R5 word length. -/
theorem lastPass_eq_dlyLast (n : ℕ) (hn : w.length = Tile.Construction.Model.Scale.wordLengthR5 n) :
    (lastPass w : ℤ) = Tile.Construction.Chain.Footprint.dlyLast n := by
  have h1 : 1 ≤ Tile.Construction.Model.Scale.wordLengthR5 n := by
    have := (Tile.Construction.Chain.Footprint.params n).2.2.2.2.2
    unfold Tile.Construction.Chain.RetentionHome.Lz at this
    omega
  rw [lastPass_eq, hn, Tile.Construction.Chain.Footprint.dlyLast,
      Tile.Construction.Chain.RetentionHome.Lz]
  omega

end Rounds

section Sched

variable {S : System 3 Label} {μ : Mode} {p0 : Parity} {w : List Bool}

variable (hw : w.head? = some true) (hL : 2 ≤ w.length)

include hw hL

end Sched

end Tile.Construction.Chain.DelayBox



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

-- source: Tile.Construction.Chain.TemplateBoxes
section

set_option autoImplicit false

namespace Tile.Construction.Chain.TemplateBoxes

open Tile.Construction.Prefix.Q6serGen (CKind chainTmpl)

open Tile.Construction.Chain.Chain (Entry Entry.cell cellsK cellsK_poly chainTurns)

open Tile.Geometry.Segments (Pt InBox InReg axisSegment axisSegment_inBox polyFrom polyline)

/-- A property closed under betweenness holds on every cell after the first corner. -/
theorem polyFrom_closed (P : Pt → Prop) (hP : ∀ a b q, P a → P b → InBox a b q → P q) :
    ∀ (a : Pt) (cs : List Pt), P a → (∀ c ∈ cs, P c) → ∀ q ∈ polyFrom a cs, P q
  | _, [], _, _, q, hq => by simp [polyFrom] at hq
  | a, c :: rest, ha, hcs, q, hq => by
    have hc : P c := hcs c List.mem_cons_self
    simp only [polyFrom, List.mem_append] at hq
    rcases hq with hq | hq
    · exact hP a c q ha hc (axisSegment_inBox a c q hq)
    · exact polyFrom_closed P hP c rest hc (fun d hd => hcs d (List.mem_cons_of_mem _ hd)) q hq

/-- **A property closed under betweenness holds on a polyline once it holds on its corners.** -/
theorem polyline_closed (P : Pt → Prop) (hP : ∀ a b q, P a → P b → InBox a b q → P q) :
    ∀ xs : List Pt, (∀ c ∈ xs, P c) → ∀ q ∈ polyline xs, P q
  | [], _, q, hq => by simp [polyline] at hq
  | a :: rest, h, q, hq => by
    simp only [polyline, List.mem_cons] at hq
    rcases hq with hq | hq
    · rw [hq]
      exact h a List.mem_cons_self
    · exact polyFrom_closed P hP a rest (h a List.mem_cons_self)
        (fun c hc => h c (List.mem_cons_of_mem _ hc)) q hq

/-- **A polyline lies in every region that contains its corners.** -/
theorem polyline_inReg {x0 x1 y0 y1 z0 z1 : ℤ} {xs : List Pt}
    (h : ∀ c ∈ xs, InReg x0 x1 y0 y1 z0 z1 c) : ∀ q ∈ polyline xs, InReg x0 x1 y0 y1 z0 z1 q :=
  polyline_closed _ (fun a b q ha hb hq => by
    unfold InReg at ha hb ⊢
    unfold InBox at hq
    omega) xs h

theorem inChainBox_between (k : CKind) (a b q : Pt) (ha : InChainBox k a)
    (hb : InChainBox k b) (hq : InBox a b q) : InChainBox k q := by
  unfold InChainBox at ha hb ⊢
  unfold InBox at hq
  omega

/-- Every turning point of a chain template lies in its box. -/
theorem chainTurns_box (k : CKind) : ∀ c ∈ chainTurns k, InChainBox k c := by
  cases k <;> simp [chainTurns, InChainBox, chainLo, chainHi]

/-- **Every cell of a chain template lies in its box.** -/
theorem chainTmpl_box (k : CKind) : ∀ e ∈ chainTmpl k, InChainBox k (Entry.cell e) := by
  intro e he
  have hc : Entry.cell e ∈ polyline (chainTurns k) := by
    rw [← cellsK_poly]
    exact List.mem_map_of_mem he
  exact polyline_closed (InChainBox k) (inChainBox_between k) _ (chainTurns_box k) _ hc

end Tile.Construction.Chain.TemplateBoxes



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

-- source: Tile.Construction.Return.TemplateTurns
section

set_option autoImplicit false

namespace Tile.Construction.Return.TemplateTurns

open Tile.Construction.Return.Generated (Entry Entry.cell startT ainFork acontT astopT binFork bcontT bstopT)

open Tile.Geometry.Segments (Pt polyline)

/-- **The seven winner-return pieces are the polylines through their turning points.** -/
theorem pieces_poly :
    startT.map Entry.cell = polyline startTurns ∧
    ainFork.map Entry.cell = polyline ainForkTurns ∧
    acontT.map Entry.cell = polyline acontTurns ∧
    astopT.map Entry.cell = polyline astopTurns ∧
    binFork.map Entry.cell = polyline binForkTurns ∧
    bcontT.map Entry.cell = polyline bcontTurns ∧
    bstopT.map Entry.cell = polyline bstopTurns := by
  decide +kernel

theorem startT_poly : startT.map Entry.cell = polyline startTurns := pieces_poly.1

theorem ainFork_poly : ainFork.map Entry.cell = polyline ainForkTurns := pieces_poly.2.1

theorem acontT_poly : acontT.map Entry.cell = polyline acontTurns := pieces_poly.2.2.1

theorem astopT_poly : astopT.map Entry.cell = polyline astopTurns := pieces_poly.2.2.2.1

theorem binFork_poly : binFork.map Entry.cell = polyline binForkTurns := pieces_poly.2.2.2.2.1

theorem bcontT_poly : bcontT.map Entry.cell = polyline bcontTurns := pieces_poly.2.2.2.2.2.1

theorem bstopT_poly : bstopT.map Entry.cell = polyline bstopTurns := pieces_poly.2.2.2.2.2.2

end Tile.Construction.Return.TemplateTurns



end

-- source: Tile.Construction.Probe.Reset
section

set_option autoImplicit false

namespace Tile.Construction.Probe.Reset

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Driver Tile.Construction.Prefix.Q6serGen

open Tile.Construction.Chain.Chain

open Tile.Construction.Probe.Probe (probeDriver luTile)

theorem return_origin (p : Parity) (k : ℕ) : (returnDriver p).origin k = cellPos (col k) := by
  funext i
  rw [Tile.Construction.Passes.Driver.Driver.origin_apply]
  fin_cases i <;> simp [returnDriver, cellPos, col, pos] <;> ring

end Tile.Construction.Probe.Reset



end

-- source: Tile.Construction.Probe.ScheduleIdx
section

set_option autoImplicit false

namespace Tile.Construction.Probe.ScheduleIdx

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.Q6serGen

open Tile.Construction.Passes.Driver

open Tile.Construction.Chain.Chain

open Tile.Construction.Probe.Probe (probeDriver)

open Tile.Construction.Probe.Reset

open Tile.Construction.Probe.Word

open Tile.Construction.Probe.RowFrame

open Tile.Construction.Probe.RowsAllCuts

open Tile.Construction.Probe.RowsRegionalComplete

open Tile.Construction.Probe.RowLedger (resetScheduleAt)

theorem placementKey_of_move (S : System 3 Label) (m : PhysicalMove 3 Label) :
    placementKey S (Move.toPlacement S m) = moveKey m := rfl

theorem keyPos_cellPos (u : Key) : keyPos (cellPos u) = u := by
  rcases u with ⟨x, y, z⟩
  rfl

theorem keyPos_translate (v p : Position 3) :
    keyPos (Position.translate v p) = addKey (keyPos v) (keyPos p) := by
  rfl

theorem decode_entry (e : Entry) : moveKey (dec e) = decodeIdx (entryIdx e) := by
  simp [moveKey, dec, Tile.Checker.TreeStock.Stock.decode, ent, entryIdx, decodeIdx,
    Tile.Construction.Prefix.PrefixReader.tileOf, keyPos_cellPos]

theorem entryList_bridge (es : List Entry) :
    (mv es).map moveKey = (es.map entryIdx).map decodeIdx := by
  simp [mv, List.map_map, decode_entry]

theorem stockList_bridge (es : List (Position 3 × ℕ)) :
    (es.map (stock.decode (N := labelCount))).map moveKey =
      (es.map (fun e => (keyPos e.1, e.2))).map decodeIdx := by
  simp [List.map_map, moveKey, Tile.Checker.TreeStock.Stock.decode, decodeIdx,
    Tile.Construction.Prefix.PrefixReader.tileOf]

theorem zip_key (xs : List (Position 3)) (ys : List ℕ) :
    (xs.zip ys).map (fun e => (keyPos e.1, e.2)) =
      (xs.map keyPos).zip ys := by
  induction xs generalizing ys with
  | nil => rfl
  | cons x xs ih =>
      cases ys with
      | nil => rfl
      | cons y ys => simp [ih]

theorem probeTemplate_bridge (p : Parity) (s : PState) (b : Bool) :
    ((probeDriver p).template s b).map moveKey =
      ((pgeomK (pgeoOf p s b)).zip (pidx p s b)).map decodeIdx := by
  rw [show (probeDriver p).template s b =
      (ptemplate p s b).map (stock.decode (N := labelCount)) from rfl]
  rw [stockList_bridge]
  simp only [ptemplate, zip_key, pgeom_key]

theorem rowOffsetKey_eq (C M : ℕ) (ds : List Bool) (k : ℕ) :
    keyPos (rowOffset C M ds k) = rowOffsetKey C M ds k := by
  rfl

/-- Coordinate translation commutes with decoding an index-level list. -/
theorem translated_moves (v : Position 3) (es : List (PhysicalMove 3 Label))
    (is : List IdxEntry)
    (h : es.map moveKey = is.map decodeIdx) :
    (es.map (translateMove v)).map moveKey =
      (shiftEntries (keyPos v) is).map decodeIdx := by
  simp only [List.map_map]
  have h' := congrArg
    (List.map (fun e : Key × PhysicalTile 3 Label =>
      (addKey (keyPos v) e.1, e.2))) h
  simpa [List.map_map, Function.comp_def, moveKey, shiftEntries, decodeIdx,
    translateMove, keyPos_translate] using h'

theorem offsetTemplate_bridge (D : Tile.Construction.Passes.Driver.Driver 3 Label)
    (v : Position 3) (template : D.State → Bool → List IdxEntry)
    (h : ∀ s b, (D.template s b).map moveKey = (template s b).map decodeIdx)
    (s : D.State) (b : Bool) :
    ((D.offset v).template s b).map moveKey =
      (shiftEntries (keyPos v) (template s b)).map decodeIdx := by
  change ((D.template s b).map (translateMove v)).map moveKey = _
  exact translated_moves v (D.template s b) (template s b) (h s b)

/-- Generic station and whole-word bridge for any raw-index template. -/
theorem passKeys_bridge (S : System 3 Label) (D : Tile.Construction.Passes.Driver.Driver 3 Label)
    (step : D.State → Bool → D.State)
    (template : D.State → Bool → List IdxEntry) (origin : ℕ → Key)
    (hstep : ∀ s b, D.step s b = step s b)
    (htemplate : ∀ s b, (D.template s b).map moveKey =
      (template s b).map decodeIdx)
    (horigin : ∀ k, keyPos (D.origin k) = origin k)
    (s : D.State) (word : List Bool) :
    (D.passSchedule S s word).map (placementKey S) =
      (passKeys step template origin s word).map decodeIdx := by
  have station (s : D.State) (b : Bool) (k : ℕ) :
      (D.stationSchedule S s b k).map (placementKey S) =
        (shiftEntries (origin k) (template s b)).map decodeIdx := by
    simpa only [Tile.Construction.Passes.Driver.Driver.stationSchedule,
        Tile.Construction.Passes.Driver.Driver.placed,
      List.map_map, Function.comp_def, placementKey_of_move, horigin k] using
      (translated_moves (D.origin k) (D.template s b) (template s b)
        (htemplate s b))
  induction word generalizing s with
  | nil => rfl
  | cons b rest ih =>
      simp only [Tile.Construction.Passes.Driver.Driver.passSchedule_cons, passKeys,
          List.map_append]
      rw [station s b rest.length, hstep s b, ih (step s b)]

theorem probePass_bridge (S : System 3 Label) (C M : ℕ)
    (ds : List Bool) (k : ℕ) (word : List Bool) :
    ((rowDriver C M ds k).passSchedule S pInitial word).map (placementKey S) =
      (probePassIdx (rowParity k) (rowOffsetKey C M ds k) pInitial word).map decodeIdx := by
  let p := rowParity k
  let v := rowOffset C M ds k
  change (((probeDriver p).offset v).passSchedule S pInitial word).map
      (placementKey S) = _
  apply passKeys_bridge S ((probeDriver p).offset v)
    (fun s b => (pdelta s b).2)
    (fun s b => shiftEntries (rowOffsetKey C M ds k)
      ((pgeomK (pgeoOf p s b)).zip (pidx p s b)))
    (fun j => (-32 * (j : ℤ), 0, 0))
  · intro s b
    rfl
  · intro s b
    simpa only [← rowOffsetKey_eq C M ds k] using
      (offsetTemplate_bridge (probeDriver p) v
        (fun s b => (pgeomK (pgeoOf p s b)).zip (pidx p s b))
        (probeTemplate_bridge p) s b)
  · intro j
    rw [Tile.Construction.Passes.Driver.Driver.offset_origin]
    simp [keyPos, Tile.Construction.Passes.Driver.Driver.origin_apply, probeDriver, pos]
    ring

theorem resetColumns_bridge (S : System 3 Label) (p : Parity) (n : ℕ)
    (word : List Bool) :
    ((resetDriver p n).passSchedule S true word).map (placementKey S) =
      (resetColumnsIdx p n true word).map decodeIdx := by
  apply passKeys_bridge S (resetDriver p n)
    (fun _ _ => false)
    (fun s _ => shiftEntries (col (-(n : ℤ))) ((colT p s).map entryIdx))
    (fun j => col j)
  · intro s b
    rfl
  · intro s b
    change (((returnDriver p).offset (cellPos (col (-(n : ℤ))))).template s b).map
      moveKey = _
    simpa only [keyPos_cellPos] using
      (offsetTemplate_bridge (returnDriver p) (cellPos (col (-(n : ℤ))))
        (fun s _ => (colT p s).map entryIdx)
        (by intro t bit; change (mv (colT p t)).map moveKey = _;
            exact entryList_bridge (colT p t)) s b)
  · intro j
    rw [resetDriver, Tile.Construction.Passes.Driver.Driver.offset_origin, return_origin]
    exact keyPos_cellPos (col j)

theorem reset_bridge (S : System 3 Label) (p : Parity) (n : ℕ) :
    (resetSchedule S p n).map (placementKey S) =
      (resetIdx p n).map decodeIdx := by
  have htail : ((tailMoves p).map (Move.toPlacement S)).map (placementKey S) =
      ((resetTail p).map entryIdx).map decodeIdx := by
    simpa only [tailMoves, List.map_map, Function.comp_def,
      placementKey_of_move] using entryList_bridge (resetTail p)
  have hhead : ((headMoves p n).map (Move.toPlacement S)).map (placementKey S) =
      (shiftEntries (col (-(n : ℤ))) ((resetHead p).map entryIdx)).map decodeIdx := by
    have h := entryList_bridge (atL (col (-(n : ℤ))) (resetHead p))
    simpa only [headMoves, List.map_map, Function.comp_def,
      placementKey_of_move, atL, entryIdx, atE, Entry.cell,
      shiftEntries, addKey] using h
  simp only [resetSchedule, resetIdx, List.map_append]
  rw [htail, resetColumns_bridge S p n (resetWord n), hhead]
  rfl

theorem chainPiece_bridge (part : CKind × ℤ) :
    (pm part).map moveKey = (chainPieceIdx part).map decodeIdx := by
  rw [show pm part = mv (atL (col part.2) (chainTmpl part.1)) from rfl]
  rw [entryList_bridge]
  simp [chainPieceIdx, atL, entryIdx, atE, Entry.cell,
    addKey, List.map_map]

theorem chainRoute_bridge (parts : List (CKind × ℤ)) :
    (route parts).map moveKey = (chainRouteIdx parts).map decodeIdx := by
  induction parts with
  | nil => rfl
  | cons part rest ih =>
      simp only [route, chainRouteIdx, List.map_append]
      rw [chainPiece_bridge, ih]

theorem chain_bridge (S : System 3 Label) (C M : ℕ) :
    ((walkMoves C M).map (Move.toPlacement S)).map (placementKey S) =
      (chainIdx C M).map decodeIdx := by
  change ((route ((.P, (C : ℤ) + 2) :: (.F, (C : ℤ) + 1) ::
    (mtail C ++ (qtail 2 C ++ wtail C M)))).map (Move.toPlacement S)).map
    (placementKey S) = _
  simpa only [List.map_map, Function.comp_def, placementKey_of_move, chainIdx] using
    chainRoute_bridge ((.P, (C : ℤ) + 2) :: (.F, (C : ℤ) + 1) ::
      (mtail C ++ (qtail 2 C ++ wtail C M)))

theorem translated_placements (S : System 3 Label) (v : Position 3)
    (es : List S.Placement) (is : List IdxEntry)
    (h : es.map (placementKey S) = is.map decodeIdx) :
    (es.map fun pl => (⟨Position.translate v pl.position, pl.tile⟩ : S.Placement)).map
      (placementKey S) =
      (shiftEntries (keyPos v) is).map decodeIdx := by
  have h' := congrArg
    (List.map (fun e : Key × PhysicalTile 3 Label =>
      (addKey (keyPos v) e.1, e.2))) h
  simpa [List.map_map, Function.comp_def, placementKey, shiftEntries, decodeIdx,
    keyPos_translate] using h'

theorem resetAt_bridge (S : System 3 Label) (v : Position 3)
    (p : Parity) (n : ℕ) :
    (resetScheduleAt S v p n).map (placementKey S) =
      (shiftEntries (keyPos v) (resetIdx p n)).map decodeIdx := by
  exact translated_placements S v (resetSchedule S p n) (resetIdx p n)
    (reset_bridge S p n)

theorem round_bridge (S : System 3 Label) (C M : ℕ)
    (ds : List Bool) (k : ℕ) :
    (roundSchedule S C M ds k).map (placementKey S) =
      (roundIdx C M ds k).map decodeIdx := by
  simp only [roundSchedule, roundIdx, List.map_append]
  rw [probePass_bridge S C M ds k]
  rw [resetAt_bridge S (rowOffset C M ds k) (rowParity k) (probeTail ds k).length]
  rw [rowOffsetKey_eq C M ds k]

theorem entrySchedule_bridge (S : System 3 Label) (C M : ℕ)
    (ds : List Bool) (k : ℕ) :
    (entrySchedule S C M ds k).map (placementKey S) =
      (entryScheduleIdx C M ds k).map decodeIdx := by
  induction k with
  | zero => exact chain_bridge S C M
  | succ k ih =>
      simp only [entrySchedule, entryScheduleIdx, List.map_append]
      rw [ih, round_bridge S C M ds k]

/-- The index schedule decodes to precisely the original canonical placement
sequence for every parameter tuple and every system over the pinned labels. -/
theorem completeSchedule_eq_idx (S : System 3 Label) (C M : ℕ)
    (ds : List Bool) :
    (completeSchedule S C M ds).map
        (fun pl => (keyPos pl.position, pl.tile)) =
      (completeScheduleIdx C M ds).map
        (fun e => (e.1, Tile.Construction.Prefix.PrefixReader.tileOf e.2)) := by
  change (completeSchedule S C M ds).map (placementKey S) =
    (completeScheduleIdx C M ds).map decodeIdx
  simp only [completeSchedule, completeScheduleIdx, List.map_append]
  rw [entrySchedule_bridge S C M ds (val ds),
    probePass_bridge S C M ds (val ds)]

end Tile.Construction.Probe.ScheduleIdx



end

-- source: Tile.Construction.Probe.TailScheduleBounds
section

set_option autoImplicit false

namespace Tile.Construction.Probe.ScheduleIdx

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.Q6serGen

open Tile.Construction.Passes.Driver

open Tile.Construction.Chain.Chain

open Tile.Construction.Probe.Probe (probeDriver)

open Tile.Construction.Probe.Reset

open Tile.Construction.Probe.Word

open Tile.Construction.Probe.RowFrame

/-- The first component of a zipped pair comes from the first list. -/
theorem fst_mem_zip {α β : Type*} : ∀ (xs : List α) (ys : List β) (t : α × β),
    t ∈ xs.zip ys → t.1 ∈ xs
  | [], _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h
  | x :: xs, y :: ys, t, h => by
      rw [List.zip_cons_cons, List.mem_cons] at h
      rcases h with h | h
      · rw [h]; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (fst_mem_zip xs ys t h)

/-- Every entry of a `passKeys` schedule comes from some station index `j`
below the word length and some (unspecified) automaton state and bit, via
the station's own template, shifted by `origin j`. The automaton state and
bit are existentially discharged because every bound used below holds
uniformly over the whole state/bit family. -/
theorem mem_passKeys {State : Type} (step : State → Bool → State)
    (template : State → Bool → List IdxEntry) (origin : ℕ → Key) :
    ∀ (s : State) (word : List Bool) (e : IdxEntry),
      e ∈ passKeys step template origin s word →
      ∃ j, j < word.length ∧ ∃ s' b, ∃ t ∈ template s' b, e = (addKey (origin j) t.1, t.2)
  | _, [], _, h => by simp [passKeys] at h
  | s, b :: rest, e, h => by
      simp only [passKeys, List.mem_append] at h
      rcases h with h | h
      · simp only [shiftEntries, List.mem_map] at h
        obtain ⟨t, ht, rfl⟩ := h
        exact ⟨rest.length, by simp only [List.length_cons]; omega, s, b, t, ht, rfl⟩
      · obtain ⟨j, hj, s', b', t, ht, he⟩ := mem_passKeys step template origin (step s b) rest e h
        exact ⟨j, by simp only [List.length_cons]; omega, s', b', t, ht, he⟩

/-- The column piece (lower path, west chain, middle fork) lies in the box of its source
paths (`Tile.Construction.Prefix.ResetSegments`). -/
theorem colT_cells {p : Parity} {s : Bool} {e : Entry} (he : e ∈ colT p s) :
    -1 ≤ e.1 ∧ e.1 ≤ 32 ∧ 8 ≤ e.2.1 ∧ e.2.1 ≤ 19 ∧ -1 ≤ e.2.2.1 ∧ e.2.2.1 ≤ 9 := by
  simp only [colT, List.mem_append] at he
  rcases he with (he | he) | he
  · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := resetLower_cells he
    exact ⟨by omega, h2, h3, h4, h5, h6⟩
  · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := resetWest_cells he
    exact ⟨by omega, by omega, h3, by omega, by omega, by omega⟩
  · obtain ⟨h1, h2, h3⟩ := resetMfork_cells he
    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩

/-- Every probe-station key lies in the station slab of its source waypoints
(`Q6serGen.pgeom_slab`): local `x ∈ [-1, 31]`, `y ∈ [-1, 20]`, `z ∈ [0, 7]`. -/
theorem pgeomK_slab {g : Nat} {e} (he : e ∈ pgeomK g) :
    -1 ≤ e.1 ∧ e.1 ≤ 31 ∧ -1 ≤ e.2.1 ∧ e.2.1 ≤ 20 ∧ 0 ≤ e.2.2 ∧ e.2.2 ≤ 7 := by
  unfold pgeomK at he
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp he
  exact Tile.Construction.Prefix.Q6serGen.pgeom_slab hq

/-- Every probe-station geometry has local `x ∈ [-1, 31]` and local `z ≤ 7`. -/
theorem pgeomK_bound (g : Nat) :
    (pgeomK g).all (fun e => decide ((-1:ℤ) ≤ e.1 ∧ e.1 ≤ 31 ∧ e.2.2 ≤ 7)) = true :=
  List.all_eq_true.mpr fun e he => by
    obtain ⟨h1, h2, -, -, -, h6⟩ := pgeomK_slab he
    exact decide_eq_true ⟨h1, h2, h6⟩

/-- Every entry of a probe pass has `z ≤ v.2.2 + 7` and `x` within the
row's own window below and `31` above the pass frame `v`. -/
theorem probePassIdx_bound (p : Parity) (v : Key) (s0 : PState) (word : List Bool)
    (e : IdxEntry) (he : e ∈ probePassIdx p v s0 word) :
    e.1.2.2 ≤ v.2.2 + 7 ∧ v.1 - 32 * (word.length : ℤ) + 31 ≤ e.1.1 ∧ e.1.1 ≤ v.1 + 31 := by
  have he' : e ∈ passKeys (fun s b => (pdelta s b).2)
      (fun s b => shiftEntries v ((pgeomK (pgeoOf p s b)).zip (pidx p s b)))
      (fun k => ((-32 * (k:ℤ), 0, 0) : Key)) s0 word := he
  obtain ⟨j, hj, s', b', t, ht, rfl⟩ := mem_passKeys _ _ _ s0 word e he'
  simp only [shiftEntries, List.mem_map] at ht
  obtain ⟨u, hu, rfl⟩ := ht
  have hg := fst_mem_zip _ _ u hu
  have hb := List.all_eq_true.mp (pgeomK_bound (pgeoOf p s' b')) u.1 hg
  simp only [decide_eq_true_eq] at hb
  obtain ⟨hxlo, hxhi, hz⟩ := hb
  simp only [addKey]
  refine ⟨by omega, by omega, by omega⟩

end Tile.Construction.Probe.ScheduleIdx



end

-- source: Tile.Construction.Chain.ProbeTailScheduleEntryPieces
section

set_option autoImplicit false

namespace Tile.Construction.Chain.ProbeTailScheduleEntryPieces

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.Q6serGen

open Tile.Construction.Probe.ScheduleIdx

open Tile.Construction.Chain.Chain

open Tile.Construction.Probe.Reset (colT)

open Tile.Construction.Probe.Word

open Tile.Construction.Probe.RowFrame

theorem mem_chainRouteIdx : ∀ (L : List (CKind × ℤ)) (e : IdxEntry),
    e ∈ chainRouteIdx L ↔ ∃ part ∈ L, e ∈ chainPieceIdx part
  | [], e => by simp [chainRouteIdx]
  | part :: L, e => by
      rw [show chainRouteIdx (part :: L) = chainPieceIdx part ++ chainRouteIdx L from rfl,
        List.mem_append, mem_chainRouteIdx L e]
      constructor
      · rintro (h | ⟨q, hq, h⟩)
        · exact ⟨part, List.mem_cons_self, h⟩
        · exact ⟨q, List.mem_cons_of_mem _ hq, h⟩
      · rintro ⟨q, hq, h⟩
        rcases List.mem_cons.mp hq with rfl | hq
        · exact Or.inl h
        · exact Or.inr ⟨q, hq, h⟩

theorem mem_entrySchedule : ∀ (C M : ℕ) (ds : List Bool) (kk : ℕ) (e : IdxEntry),
    e ∈ entryScheduleIdx C M ds kk ↔ e ∈ chainIdx C M ∨ ∃ k < kk, e ∈ roundIdx C M ds k
  | C, M, ds, 0, e => by simp [entryScheduleIdx]
  | C, M, ds, kk + 1, e => by
      rw [show entryScheduleIdx C M ds (kk + 1) =
          entryScheduleIdx C M ds kk ++ roundIdx C M ds kk from rfl,
        List.mem_append, mem_entrySchedule C M ds kk e]
      constructor
      · rintro ((h | ⟨k, hk, h⟩) | h)
        · exact Or.inl h
        · exact Or.inr ⟨k, by omega, h⟩
        · exact Or.inr ⟨kk, by omega, h⟩
      · rintro (h | ⟨k, hk, h⟩)
        · exact Or.inl (Or.inl h)
        · by_cases hkk : k = kk
          · subst hkk; exact Or.inr h
          · exact Or.inl (Or.inr ⟨k, by omega, h⟩)

theorem mem_complete (C M : ℕ) (ds : List Bool) (e : IdxEntry) :
    e ∈ completeScheduleIdx C M ds ↔
      e ∈ chainIdx C M ∨ (∃ k ≤ val ds, e ∈ rowIdx C M ds k) ∨
        ∃ k < val ds, e ∈ resetAbs C M ds k := by
  rw [completeScheduleIdx, List.mem_append, mem_entrySchedule]
  constructor
  · rintro ((h | ⟨k, hk, h⟩) | h)
    · exact Or.inl h
    · rcases List.mem_append.mp h with h | h
      · exact Or.inr (Or.inl ⟨k, hk.le, h⟩)
      · exact Or.inr (Or.inr ⟨k, hk, h⟩)
    · exact Or.inr (Or.inl ⟨val ds, le_rfl, h⟩)
  · rintro (h | ⟨k, hk, h⟩ | ⟨k, hk, h⟩)
    · exact Or.inl (Or.inl h)
    · rcases Nat.lt_or_ge k (val ds) with hlt | hge
      · exact Or.inl (Or.inr ⟨k, hlt, List.mem_append_left _ h⟩)
      · have : k = val ds := le_antisymm hk hge
        subst this
        exact Or.inr h
    · exact Or.inl (Or.inr ⟨k, hk, List.mem_append_right _ h⟩)

end Tile.Construction.Chain.ProbeTailScheduleEntryPieces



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

theorem destination_ne_source (e : Edge) : destination e ≠ e.1 := by
  intro h
  apply sideStep_ne_zero e.2
  have h' : sideStep e.2 + e.1 = 0 + e.1 := by simpa [destination, Position.translate] using h
  exact add_right_cancel h'

theorem Lz_nonneg (n : ℕ) : 0 ≤ Lz n := by unfold Lz; positivity

theorem hz_nonneg (n : ℕ) : 0 ≤ hz n := by unfold hz; positivity

theorem embed_injective : Function.Injective slice.embed :=
  slice.project_embed.injective

open Tile.Construction.Prefix.ReaderChainJoin (DeliveredInput)

end Tile.Construction.Model.ServiceInstallLayout



end

-- source: Tile.Construction.Model.ServiceModel
section

set_option autoImplicit false

namespace Tile.Construction.Model.ServiceModel

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.ATAM.R5Service

open Tile.Construction.Probe.CrossBlock

open Tile.Construction.Model.ServiceInstallLayout

open Tile.Construction.Model.Scale (Pt)

open Tile.Construction.Chain.RetentionHome (place)

variable {SL : Type} [DecidableEq SL] {TT : Type}

theorem centred_at (n : ℕ) (q : Position 3) (w : Pt) :
    centred n q (Tile.Construction.Chain.RetentionCommit.at_ n q w) = w := by
  obtain ⟨w1, w2, w3⟩ := w
  simp [centred, Tile.Construction.Chain.RetentionCommit.at_,
      Tile.Construction.Chain.RetentionHome.vec]

end Tile.Construction.Model.ServiceModel



end

-- source: Tile.Construction.Chain.RegionOwned
section

set_option autoImplicit false

namespace Tile.Construction.Chain.RegionOwned

open Tile.ATAM Tile.Geometry Tile.Blocks

open Tile.ATAM.R5Service (Macro Side Edge Cell Tile3)

open Tile.Construction.Model.ServiceInstallLayout

open Tile.Construction.Model.ServiceModel

open Tile.Construction.Intake.Lane (lanePt laneCell)

open Tile.Construction.Chain.RetentionCommit (InCube at_)

open Tile.Construction.Model.Scale (Pt)

open Tile.Construction.Chain.RetentionHome (Lz hz)

open Tile.Construction.Native.RetentionNotch (depthOf)

/-- The scale facts: `H = 17h + 170` and `17h ≥ 32L + 501`. -/
theorem scale_facts (n : ℕ) :
    Tile.Construction.Model.Repr.halfScale n = 17 * hz n + 170 ∧ 32 * Lz n + 501 ≤ 17 * hz n ∧ 0 ≤
        Lz n ∧
      0 ≤ hz n := by
  have hH := Tile.Construction.Chain.RetentionHome.halfScale_eq n
  have hW := Tile.Construction.Chain.RetentionSeedLayout.half_ge_width n
  exact ⟨hH, by omega, Lz_nonneg n, hz_nonneg n⟩

variable {SL : Type} [DecidableEq SL] {TT : Type}

end Tile.Construction.Chain.RegionOwned



end

-- source: Tile.Construction.Intake.LaneExtra
section

set_option autoImplicit false

namespace Tile.Construction.Intake.LaneExtra

open Tile.ATAM Tile.Geometry Tile.Blocks

open Tile.ATAM.R5Service (Macro Side Edge Cell Tile3)

open Tile.Construction.Model.ServiceInstallLayout

open Tile.Construction.Intake.Lane

open Tile.Construction.Seed.LaneVacant

open Tile.Construction.Model.Scale (Pt)

open Tile.Construction.Chain.RetentionCommit (InCube at_ dirOf)

open Tile.Construction.Chain.RetentionHome (Lz hz vec)

open Tile.Construction.Chain.RetentionSeedLayout

open Tile.Construction.Probe.ScheduleIdx

open Tile.Construction.Prefix.Q6serGen (CKind chainTmpl)

open Tile.Construction.Chain.Chain (mtail qtail wtail)

open Tile.Construction.Probe.Word (val probeWord rowWord)

@[simp] theorem keyPos_0 (q : Key) : keyPos q 0 = q.1 := rfl

@[simp] theorem keyPos_1 (q : Key) : keyPos q 1 = q.2.1 := rfl

@[simp] theorem keyPos_2 (q : Key) : keyPos q 2 = q.2.2 := rfl

variable {SL : Type}

end Tile.Construction.Intake.LaneExtra



end

-- source: Tile.Construction.Probe.RegionBounds
section

set_option autoImplicit false

namespace Tile.Construction.Probe.RegionBounds

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.Q6serGen

open Tile.Construction.Passes.Driver

open Tile.Construction.Passes.Declared

open Tile.Construction.Chain.Chain

open Tile.Construction.Probe.Probe (probeDriver)

open Tile.Construction.Probe.Reset

open Tile.Construction.Probe.Word

open Tile.Construction.Probe.RowFrame

open Tile.Construction.Probe.RowLedger

open Tile.Construction.Probe.RowsAllCuts

open Tile.Construction.Probe.ScheduleIdx

open Tile.Construction.Prefix.ProbeTailDiagnosticInitialMaterial

/-- Every chain route move sits at the key of a `chainIdx` entry. -/
theorem walk_key {C M : ℕ} {mv : PhysicalMove 3 Label} (h : mv ∈ walkMoves C M) :
    ∃ e ∈ chainIdx C M, keyPos mv.1 = e.1 := by
  have hb := congrArg (List.map Prod.fst) (chainRoute_bridge ((.P, (C : ℤ) + 2) ::
    (.F, (C : ℤ) + 1) :: (mtail C ++ (qtail 2 C ++ wtail C M))))
  simp only [List.map_map] at hb
  have hmem : keyPos mv.1 ∈ (route ((.P, (C : ℤ) + 2) :: (.F, (C : ℤ) + 1) ::
      (mtail C ++ (qtail 2 C ++ wtail C M)))).map (Prod.fst ∘ moveKey) :=
    List.mem_map.mpr ⟨mv, h, rfl⟩
  rw [hb] at hmem
  obtain ⟨e, he, hk⟩ := List.mem_map.mp hmem
  exact ⟨e, he, hk.symm⟩

section Ret

open Tile.Construction.Return.WinnerReturnForced

theorem boxB_mem {xl xh yl yh zl zh : ℤ} {L : List Cell} (h : boxB xl xh yl yh zl zh L = true)
    {c : Cell} (hc : c ∈ L) :
    xl ≤ c.1 ∧ c.1 ≤ xh ∧ yl ≤ c.2.1 ∧ c.2.1 ≤ yh ∧ zl ≤ c.2.2 ∧ c.2.2 ≤ zh :=
  of_decide_eq_true (List.all_eq_true.mp h c hc)

/-- A cell of a polyline lies in a box once the turning points do
(`Tile.Construction.Chain.TemplateBoxes.polyline_inReg`). -/
theorem inBox_of_poly {xl xh yl yh zl zh : ℤ} {xs : List Segments.Pt}
    (h : ∀ c ∈ xs, Segments.InReg xl xh yl yh zl zh c) {c : Cell}
    (hc : c ∈ Segments.polyline xs) :
    decide (xl ≤ c.1 ∧ c.1 ≤ xh ∧ yl ≤ c.2.1 ∧ c.2.1 ≤ yh ∧ zl ≤ c.2.2 ∧ c.2.2 ≤ zh) = true :=
  decide_eq_true (Tile.Construction.Chain.TemplateBoxes.polyline_inReg h c hc)

theorem box_h : boxB (-2) 49 8 39 1 12 hCells = true := by
  refine List.all_eq_true.mpr fun c hc => ?_
  simp only [hCells, List.map_append, List.mem_append,
      Tile.Construction.Return.TemplateTurns.startT_poly,
    Tile.Construction.Return.TemplateTurns.ainFork_poly] at hc
  rcases hc with hc | hc <;>
    exact inBox_of_poly (by
      simp [Tile.Construction.Return.TemplateTurns.startTurns,
          Tile.Construction.Return.TemplateTurns.ainForkTurns, Segments.InReg]) hc

theorem box_aP : boxB (-2) 31 8 8 4 12 aPCells = true := by
  refine List.all_eq_true.mpr fun c hc => ?_
  simp only [aPCells, aPeriod, List.map_append, List.mem_append,
      Tile.Construction.Return.TemplateTurns.acontT_poly,
    Tile.Construction.Return.TemplateTurns.ainFork_poly] at hc
  rcases hc with hc | hc <;>
    exact inBox_of_poly (by
      simp [Tile.Construction.Return.TemplateTurns.acontTurns,
          Tile.Construction.Return.TemplateTurns.ainForkTurns, Segments.InReg]) hc

theorem box_astop : boxB (-2) (-1) 3 8 6 12 astopCells = true := by
  refine List.all_eq_true.mpr fun c hc => ?_
  simp only [astopCells, Tile.Construction.Return.TemplateTurns.astopT_poly] at hc
  exact inBox_of_poly (by simp [Tile.Construction.Return.TemplateTurns.astopTurns, Segments.InReg])
      hc

theorem box_bin : boxB (-2) 1 2 4 (-1) 12 binCells = true := by
  refine List.all_eq_true.mpr fun c hc => ?_
  simp only [binCells, Tile.Construction.Return.TemplateTurns.binFork_poly] at hc
  exact inBox_of_poly (by simp [Tile.Construction.Return.TemplateTurns.binForkTurns,
      Segments.InReg]) hc

theorem box_bP : boxB (-2) 1 2 20 (-1) 12 bPCells = true := by
  refine List.all_eq_true.mpr fun c hc => ?_
  simp only [bPCells, bPeriod, List.map_append, List.mem_append,
      Tile.Construction.Return.TemplateTurns.bcontT_poly,
    Tile.Construction.Return.TemplateTurns.binFork_poly] at hc
  rcases hc with hc | hc <;>
    exact inBox_of_poly (by
      simp [Tile.Construction.Return.TemplateTurns.bcontTurns,
          Tile.Construction.Return.TemplateTurns.binForkTurns, Segments.InReg]) hc

theorem box_bstop : boxB (-2) 1 (-4) 5 (-1) 12 bstopCells = true := by
  refine List.all_eq_true.mpr fun c hc => ?_
  simp only [bstopCells, Tile.Construction.Return.TemplateTurns.bstopT_poly] at hc
  exact inBox_of_poly (by simp [Tile.Construction.Return.TemplateTurns.bstopTurns, Segments.InReg])
      hc

theorem box_cprime : boxB (-3) (-3) (-4) (-4) 12 12
    [Tile.Construction.Return.Generated.cprimeIn.cell] =
    true := by
  simp [boxB, Tile.Construction.Return.Generated.cprimeIn,
      Tile.Construction.Return.Generated.Entry.cell]

/-- Every RET template cell (walk and `C'` entry), with horizontal parameter
`n` and vertical parameter `m`, lies in `[-3, 32n+49] × [-4, 17m+39] × [-1, 12]`. -/
theorem retTemplate_bounds {n m : ℕ} {c : Cell} (h : c ∈ cellsWA n m ++ cellsWB m) :
    -3 ≤ c.1 ∧ c.1 ≤ 32 * (n : ℤ) + 49 ∧ -4 ≤ c.2.1 ∧ c.2.1 ≤ 17 * (m : ℤ) + 39 ∧
      -1 ≤ c.2.2 ∧ c.2.2 ≤ 12 := by
  have hm : (0 : ℤ) ≤ m := by positivity
  rcases List.mem_append.mp h with h | h
  · rcases mem_cellsWA h with ⟨a, ha, x, hx, rfl⟩ | ⟨a, ha, x, hx, rfl⟩ | ⟨a, ha, x, hx, rfl⟩
    · have := boxB_mem box_h hx
      simp only [Tile.Construction.Return.WinnerReturnForced.addCell, aAnchor]
      omega
    · have := boxB_mem box_aP hx
      simp only [Tile.Construction.Return.WinnerReturnForced.addCell, aAnchor]
      omega
    · have := boxB_mem box_astop hx
      simp only [Tile.Construction.Return.WinnerReturnForced.addCell, aAnchor]
      omega
  · rcases mem_cellsWB h with ⟨a, ha, x, hx, rfl⟩ | ⟨a, ha, x, hx, rfl⟩ |
        ⟨a, ha, x, hx, rfl⟩ | ⟨a, ha, x, hx, rfl⟩
    · have := boxB_mem box_bin hx
      simp only [Tile.Construction.Return.WinnerReturnForced.addCell, bAnchor]
      omega
    · have := boxB_mem box_bP hx
      simp only [Tile.Construction.Return.WinnerReturnForced.addCell, bAnchor]
      omega
    · have := boxB_mem box_bstop hx
      simp only [Tile.Construction.Return.WinnerReturnForced.addCell, bAnchor]
      omega
    · have := boxB_mem box_cprime hx
      simp only [Tile.Construction.Return.WinnerReturnForced.addCell, bAnchor]
      omega

end Ret

end Tile.Construction.Probe.RegionBounds



end

-- source: Tile.Construction.Chain.Word
section

set_option autoImplicit false

namespace Tile.Construction.Chain.Word

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.ATAM.R5Service (Edge)

open Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Chain.MarkedCounter (Stage)

open Tile.Construction.Chain.MarkedCounter.V2

open Tile.Construction.Select.SiteIndex (bits bits_cons bits_append)

open Tile.Construction.Select.Select (encF enc)

theorem recsFrom_cb (c : Content) (mk : Marks) (x : List (List (Bool × Bool))) :
    ∀ (k r : ℕ), recsFrom { c with cb := x } mk r k = recsFrom c mk r k
  | 0, _ => rfl
  | k + 1, r => by simp only [recsFrom, recsFrom_cb c mk x k (r + 1)]; rfl

section Codec

open Tile.Construction.Select.CarriedWordSelection (codeContent)

open Tile.Construction.Seed.MacroSeedWord (seedCB seedProbe seedWord seedContent seedMarks)

open Tile.Construction.Model.WordCodec (tileIdx)

variable (code : CanonicalTargetCode 2) (hcode : code.Valid) (n : ℕ) (hn : code.tiles.length = n)

end Codec

end Tile.Construction.Chain.Word



end

-- source: Tile.Construction.Return.CdNativeJ
section

set_option autoImplicit false

namespace Tile.Construction.Return.CdNativeJ

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Labels.CDprime

open Tile.Construction.Passes.Out.BtermLiftJ (Pt dv mv P GoodStep GoodRoute walk blk)

theorem map_fst_toMove (s : Pt) (l : List (Pt × RT)) :
    (l.map (toMove s)).map Prod.fst = (l.map Prod.fst).map (fun c => P (c + s)) := by
  simp [toMove, List.map_map, Function.comp_def]

theorem persM_fst : ∀ k, (persM k).map Prod.fst = (persC k).map P
  | 0 => rfl
  | k + 1 => by
    rw [persM, persC, List.map_append, List.map_append, persM_fst k, map_fst_toMove,
      List.map_map]
    rfl

theorem routeM_fst (k : ℕ) : (routeM k).map Prod.fst = (cellsK k).map P := by
  simp only [routeM, cellsK, tailM, List.map_append, persM_fst, List.map_map]
  rfl

theorem mem_persC {c : Pt} : ∀ {k : ℕ}, c ∈ persC k →
    ∃ j, 1 ≤ j ∧ j ≤ k ∧ ∃ c0 ∈ perC, c = c0 + sh j
  | 0, h => by simp [persC] at h
  | k + 1, h => by
    rw [persC, List.mem_append, List.mem_map] at h
    rcases h with ⟨c0, hc0, rfl⟩ | h
    · exact ⟨k + 1, by omega, le_rfl, c0, hc0, rfl⟩
    · obtain ⟨j, h1, h2, c0, hc0, rfl⟩ := mem_persC h
      exact ⟨j, h1, by omega, c0, hc0, rfl⟩

section Transport

variable {La L' : Type} [DecidableEq La] [DecidableEq L']

open Tile.Construction.Passes.Choice (Entry)

end Transport

section Joint

variable {L' : Type} [DecidableEq L']

open Tile.Construction.Passes.Choice (Entry)

theorem routeM_eq (k : ℕ) : routeM k = bodyM k ++ [toMove (sh 0) gateEntry] := by
  simp [routeM, bodyM, tailM]

theorem routeJ_append (f : PhysicalTile 3 Port → PhysicalTile 3 L')
    (ρ : Position 3 → Position 3) (k : ℕ) :
    routeJ f ρ k ++ [gateJ f ρ] = (routeM k).map (mapM ρ f) := by
  simp [routeJ, gateJ, routeM_eq]

theorem routeJ_cells (f : PhysicalTile 3 Port → PhysicalTile 3 L')
    (ρ : Position 3 → Position 3) (k : ℕ) :
    (routeJ f ρ k ++ [gateJ f ρ]).map Prod.fst = (cellsK k).map fun c => ρ (P c) := by
  rw [routeJ_append]
  have h := congrArg (List.map ρ) (routeM_fst k)
  simp only [List.map_map, Function.comp_def] at h ⊢
  simpa [mapM] using h

end Joint

noncomputable section

section Native

open Tile.Simulation Tile.Blocks

open Tile.Construction.Model.Witness (R5CodeData)

open Tile.Construction.Passes.Choice (Entry)

open Tile.ATAM.R5Service (Macro)

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  (D : R5CodeData Tile.Construction.Platform.TileNumbering.platform
      Tile.Construction.Platform.TileNumbering.tileIndex code
    hcode)

theorem gate_mem_cellsK (k : ℕ) : ((-1, 1, 0) : Pt) + sh 0 ∈ cellsK k := by
  refine List.mem_append_right _ (List.mem_append_right _ ?_)
  exact List.mem_map_of_mem (f := (· + sh 0)) (by decide : ((-1, 1, 0) : Pt) ∈ tailC)

/-- The entries of the native C′/D′ schedule sit at C′/D′ cells. -/
theorem cdSched_cell {f : PhysicalTile 3 Port → PhysicalTile 3 String}
    {ρ : Position 3 → Position 3} {k : ℕ} {e : Entry 3 String} (he : e ∈ cdSchedJ f ρ k) :
    ∃ c ∈ cellsK k, e.1.1 = ρ (P c) := by
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp he
  have : m.1 ∈ (routeJ f ρ k ++ [gateJ f ρ]).map Prod.fst :=
    List.mem_map_of_mem (List.mem_append_left _ hm)
  rw [routeJ_cells] at this
  obtain ⟨c, hc, h⟩ := List.mem_map.mp this
  exact ⟨c, hc, h.symm⟩

theorem cdFull_cell {f : PhysicalTile 3 Port → PhysicalTile 3 String}
    {ρ : Position 3 → Position 3} {k : ℕ} {e : Entry 3 String} (he : e ∈ cdFullJ f ρ k) :
    ∃ c ∈ cellsK k, e.1.1 = ρ (P c) := by
  rcases List.mem_append.mp he with he | he
  · exact cdSched_cell he
  · rw [List.mem_singleton] at he
    subst he
    exact ⟨_, gate_mem_cellsK k, rfl⟩

open Tile.Construction.Return.Generated (inventoryTileAt cprimeIn bstopT)

end Native

end

end Tile.Construction.Return.CdNativeJ



end

-- source: Tile.Construction.Return.RetResidue
section

set_option autoImplicit false

set_option linter.unusedSectionVars false

namespace Tile.Construction.Return.RetResidue

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Choice (Entry)

open Tile.Construction.Return.RetNativeJ

open Tile.Construction.Return.Generated

open Tile.Construction.Return.WinnerReturnForced

open Tile.Construction.Model.Witness (R5CodeData)

open Tile.ATAM.R5Service (Macro Side Cell)

open Tile.Construction.Race (Race55Source.zp)

open Tile.Construction.Native.QT (rhoPow)

section Spelling

end Spelling

section Lane

open Tile.Construction.Family.FamNativeIntake (AffineFrame laneFrame)

open Tile.Construction.Model.ServiceInstallLayout (incoming opp destination_incoming gX gY rotSide)

open Tile.Construction.Chain.RetentionHome (Lz hz)

open Tile.Construction.Chain.RetentionCommit (at_)

open Tile.Construction.Prefix.ReaderRetFrame (retBase)

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  (D : R5CodeData Tile.Construction.Platform.TileNumbering.platform
      Tile.Construction.Platform.TileNumbering.tileIndex code
    hcode)

theorem rotSide_vertical (d : Side) : rotSide d ((0, 0, -14) : Tile.Construction.Model.Scale.Pt) =
    (0, 0, -14) := by
  fin_cases d <;> rfl

/-- The lane's linear part for side `s` is the tile rotation of frame `2`. -/
theorem lane_rotP (s : Side) :
    (rhoPow ((opp s : Fin 4) : ℕ)).rotatePosition = rotP 2 s := by
  funext p
  fin_cases s <;> funext i <;> fin_cases i <;>
    simp [rotP, rhoPow, Tile.Construction.Native.QT.comp, Tile.Construction.Native.QT.rho,
        QuarterTurn.rotatePosition, opp]

end Lane

section Readers

open Tile.Construction.Prefix.ReaderRetFrame (retBase)

variable {L : Type} [DecidableEq L] {U : System 3 L}

end Readers

end Tile.Construction.Return.RetResidue



end

-- source: Tile.Construction.Native.ZoneTable
section

open Tile.Construction.Return.CdNativeJ (cdFullJ cellsK cdOff cdFull_cell mem_persC sh)

set_option autoImplicit false

namespace Tile.Construction.Native.ZoneTable

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.ATAM.R5Service (Macro Side Edge Cell)

open Tile.Construction.Chain.RetentionCommit (InCube at_)

open Tile.Construction.Chain.RetentionHome (Lz hz vec place Leg)

open Tile.Construction.Model.Scale (Pt rot rot1)

open Tile.Construction.Chain.Footprint (chainLegs ChainLeg kindBox stdBox dlyBox)

open Tile.Construction.Race (Race55Source.zp Race55Source.zm)

section Centre

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  (D : Tile.Construction.Model.Witness.R5CodeData Tile.Construction.Platform.TileNumbering.platform
      Tile.Construction.Platform.TileNumbering.tileIndex code hcode)

end Centre

open Tile.Construction.Chain.Footprint (params yF T1 T31 T32 T33 chain0 chain1 chain3)

open Tile.Construction.Model.ServiceInstallLayout (embed_injective)

open Tile.Construction.Chain.RetentionCommit (InStrip recv dirOf)

open Tile.Construction.Model.ServiceInstallLayout (incoming destination destination_incoming)

section Selected2

open Tile.Construction.Passes.Out.BtermLiftJ (P)

open Tile.Checker.FiniteSingletonTrace (PhysicalTile)

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  (D : Tile.Construction.Model.Witness.R5CodeData Tile.Construction.Platform.TileNumbering.platform
      Tile.Construction.Platform.TileNumbering.tileIndex code hcode)

end Selected2

section Carried

open Tile.Construction.Prefix.ReaderRetFrame (qFrame)

open Tile.Construction.Model.PayloadScale (r5C)

open Tile.Construction.Model.ServiceInstallLayout (opp)

variable {SL : Type} [DecidableEq SL] {U : System 3 SL}

end Carried

section TailCells

open Tile.Construction.Intake.TailConcrete (apexOff)

open Tile.Construction.Model.ServiceInstallLayout (incoming opp)

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  (D : Tile.Construction.Model.Witness.R5CodeData Tile.Construction.Platform.TileNumbering.platform
      Tile.Construction.Platform.TileNumbering.tileIndex code hcode)

/-- `apexOff` stays in `x ∈ [-18, 0]`, `y ∈ [-37, -1]`. -/
theorem apexOff_bounds (k : Fin 55) :
    -18 ≤ apexOff k 0 ∧ apexOff k 0 ≤ 0 ∧ -37 ≤ apexOff k 1 ∧ apexOff k 1 ≤ -1 := by
  obtain ⟨k, hk⟩ := k
  unfold apexOff
  by_cases h : k ≤ 18 <;> simp [h] <;> omega

end TailCells

end Tile.Construction.Native.ZoneTable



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

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  (D : R5CodeData Tile.Construction.Platform.TileNumbering.platform
      Tile.Construction.Platform.TileNumbering.tileIndex code
    hcode)

end Bridge

end Tile.Construction.Intake.TailRuns



end

-- source: Tile.Construction.Intake.ProbeTailInTailNative
section

set_option autoImplicit false

namespace Tile.Construction.Intake.ProbeTailInTailNative

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.ATAM.R5Service (Macro Side Tile3)

open Tile.Construction.Prefix.Q6serGen

open Tile.Construction.Chain.Chain

open Tile.Construction.Probe.Reset

open Tile.Construction.Probe.Word (val rowWord probeWord)

open Tile.Construction.Probe.RowFrame (rowParity probeTail)

open Tile.Construction.Probe.ScheduleIdx

open Tile.Construction.Model.PayloadScale (r5C r5M)

open Tile.Construction.Seed.MacroSeedWord (seedProbe)

open Tile.Construction.Chain.RetentionHome (Lz hz)

open Tile.Construction.Model.Scale (Pt rot)

open Tile.Construction.Model.ServiceInstallLayout (incoming opp)

/-- Transport physical-schedule membership without evaluating that schedule. -/
theorem schedCell_of_complete_mem (S : System 3 Tile.Construction.Prefix.Q6serGen.Label)
    (C M : ℕ) (ds : List Bool) {pl : S.Placement}
    (hpl : pl ∈ Tile.Construction.Probe.RowsRegionalComplete.completeSchedule S C M ds) :
    SchedCell C M ds (keyPos pl.position) := by
  have hm : (keyPos pl.position, pl.tile) ∈
      (Tile.Construction.Probe.RowsRegionalComplete.completeSchedule S C M ds).map
        (fun p => (keyPos p.position, p.tile)) :=
    List.mem_map.mpr ⟨pl, hpl, rfl⟩
  rw [completeSchedule_eq_idx S C M ds] at hm
  obtain ⟨e, he, heq⟩ := List.mem_map.mp hm
  change keyPos pl.position ∈ (completeScheduleIdx C M ds).map Prod.fst
  exact List.mem_map.mpr ⟨e, he, congrArg Prod.fst heq⟩

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  (D : Tile.Construction.Model.Witness.R5CodeData Tile.Construction.Platform.TileNumbering.platform
    Tile.Construction.Platform.TileNumbering.tileIndex code hcode)

end Tile.Construction.Intake.ProbeTailInTailNative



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

theorem bitRun_length {State : Type} (delta : State → Bool → Bool × State) :
    ∀ (s : State) (w : List Bool), (bitRun delta s w).1.length = w.length
  | _, [] => rfl
  | s, b :: w => by simp only [bitRun, List.length_cons, bitRun_length delta _ w]

theorem output_length (m : Engine) (w : List Bool) : (Engine.output m w).length = w.length :=
  bitRun_length _ _ _

theorem tdm_bitRun (j : Fin 3) :
    ∀ (s : (Engine.tdm j).State) (w : List Bool), (bitRun (Engine.tdm j).delta s w).1 = w
  | _, [] => rfl
  | s, b :: w => by
    simp only [bitRun]
    rw [tdm_bitRun j _ w]
    rfl

theorem tdm_output (j : Fin 3) (w : List Bool) : Engine.output (.tdm j) w = w :=
  tdm_bitRun j _ w

end Tile.Construction.Passes.Delay.Generation



end

-- source: Tile.Construction.Transport.BayWord
section

set_option autoImplicit false

namespace Tile.Construction.Transport.BayWord

open Tile.Construction.Passes.Out.CarriedWord (Content Marks render stage cursorMarks)

open Tile.Construction.Select.SiteIndex (bits)

open Tile.Construction.Passes.Fan.StructuralWord (fanRun fanInit bayBit chainDigits fan_word)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root)

/-- **The marks of the bay word**: the stage marks after the last ALIGN/PACE phase. -/
theorem stage_fan (lv : ℕ × Fin 4) {j n : ℕ} (hj : j < n) :
    stage lv j n (n + 1) = ⟨none, none, some (j + 1), some lv, none, some j⟩ := by
  unfold stage cursorMarks
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]

theorem stage_fan_sstar (lv : ℕ × Fin 4) (j n : ℕ) (hj : j < n) :
    (stage lv j n (n + 1)).sstar = none := by rw [stage_fan lv hj]

theorem stage_fan_bdag (lv : ℕ × Fin 4) (j n : ℕ) (hj : j < n) :
    (stage lv j n (n + 1)).bdag = some (j + 1) := by rw [stage_fan lv hj]

end Tile.Construction.Transport.BayWord



end

-- source: Tile.Construction.Travel.Word
section

set_option autoImplicit false

namespace Tile.Construction.Travel.Word

open Tile.Construction.Encoding.SideEncoder (Mark)

open Tile.Construction.Passes.Out.CarriedWord (Content Marks render recsFrom recSyms segsOf segSyms flagSyms postSyms sTarget)

open Tile.Construction.Travel.RouteOK (bitS sS eS dS ctrSyms trvWord trvWord0 symBits ctrOf anyW Stage StageOK TailOK PostSafe tRun modeAt prog exitKey PK Ctr)

open Tile.Construction.Select.SiteIndex (bits)

open Tile.Construction.Select.Select (encF enc)

open Tile.Construction.Seed.MacroSeedWord (seedCB seedCounters pad5)

open Tile.Construction.Travel.TrvKey (Key Mode)

open Tile.Construction.Travel.TrvControl (finalKey initial FinalKey)

open Tile.Construction.Passes.Out.OutgoingSource (Engine)

theorem bitRun_travel (μ : Mode) : ∀ (s : Tile.Construction.Travel.TrvControl.State)
    (w : List Bool),
    Tile.Construction.Passes.Out.OutgoingSource.bitRun (Engine.delta (.travel μ)) s w = tRun s w
  | _, [] => rfl
  | s, b :: w => by
      have ih := bitRun_travel μ (Tile.Construction.Travel.TrvControl.step s b) w
      simp only [Tile.Construction.Passes.Out.OutgoingSource.bitRun, tRun, Engine.delta]
      rw [ih]
      rfl

/-- **TravelSymBridge-1.** The installed TRAVEL engine is `tRun` from its header state. -/
theorem engine_travel_eq_tRun (μ : Mode) (w : List Bool) :
    Engine.output (.travel μ) w = (tRun (initial μ) w).1 ∧
      Engine.finalState (.travel μ) w = (tRun (initial μ) w).2 := by
  have h := bitRun_travel μ (initial μ) w
  exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩

theorem symBits_toT_sym (s : Tile.Construction.Passes.Out.CarriedWord.Sym) : symBits (toT s) =
    encF s := by
  cases s <;> rfl

theorem symBits_append (l₁ l₂ : List Tile.Construction.Travel.RouteOK.Sym) :
    symBits (l₁ ++ l₂) = symBits l₁ ++ symBits l₂ := by
  simp [symBits]

/-- **TravelSymBridge-2.** -/
theorem symBits_toT (l : List Tile.Construction.Passes.Out.CarriedWord.Sym) :
    symBits (l.flatMap toT) = bits l := by
  induction l with
  | nil => rfl
  | cons s l ih =>
      rw [List.flatMap_cons, symBits_append, ih, symBits_toT_sym,
          Tile.Construction.Select.SiteIndex.bits_cons]

theorem toT_cnts (c : List (Bool × Bool)) :
    (c.map fun x => Tile.Construction.Passes.Out.CarriedWord.Sym.cnt x.1 x.2).flatMap toT =
        ctrSyms c := by
  induction c with
  | nil => rfl
  | cons x c ih =>
      obtain ⟨b, a⟩ := x
      rw [List.map_cons, List.flatMap_cons, ih]
      rfl

theorem toT_cbSyms_unstarred (ss : Option ℕ) : ∀ (i : ℕ) (cs : List (List (Bool × Bool))),
    (∀ j, i ≤ j → j < i + cs.length → ss ≠ some j) →
    (Tile.Construction.Passes.Out.CarriedWord.cbSyms ss i cs).flatMap toT =
        Tile.Construction.Travel.RouteOK.cbSyms cs
  | _, [], _ => rfl
  | i, c :: cs, h => by
      have hi : decide (ss = some i) = false := by
        simpa using h i le_rfl (by simp)
      have ih := toT_cbSyms_unstarred ss (i + 1) cs
        (fun j h1 h2 => h j (by omega) (by simp; omega))
      simp only [Tile.Construction.Passes.Out.CarriedWord.cbSyms, hi, List.flatMap_cons,
          List.flatMap_append, toT_cnts, ih]
      rfl

theorem trvTail_eq (c : Content) (mk : Marks) (x : List (List (Bool × Bool))) (y : Option ℕ) :
    trvTail { c with cb := x } { mk with sstar := y } = trvTail c mk := by
  simp only [trvTail, Tile.Construction.Chain.Word.recsFrom_cb,
      Tile.Construction.Chain.Word.recsFrom_sstar]
  rfl

/-- A rendered word with the star on the counter `ctr` is `trvWord`. -/
theorem render_toT_star (c : Content) (mk : Marks) (pre : List Ctr) (ctr : Ctr)
    (post : List Ctr) (hcb : c.cb = pre ++ ctr :: post) (hs : mk.sstar = some pre.length) :
    (render c mk).flatMap toT = trvWord c.dig.1 c.dig.2 pre ctr post (trvTail c mk) := by
  have h1 := toT_cbSyms_unstarred (some pre.length) 0 pre (fun j _ h2 => by simp; omega)
  have h2 := toT_cbSyms_unstarred (some pre.length) (pre.length + 1) post
    (fun j h1 _ => by simp; omega)
  rw [Tile.Construction.Chain.Word.render_eq, hcb, cw_cbSyms_append, hs, Nat.zero_add]
  simp only [Tile.Construction.Passes.Out.CarriedWord.cbSyms, List.flatMap_append,
      List.flatMap_cons, h1, h2, toT_cnts,
    decide_true, Tile.Construction.Chain.Word.tailSyms, trvWord, trvTail, List.cons_append,
        List.append_assoc]
  rfl

/-- A rendered word with no star whose counter block is `pre ++ ctr :: post` is `trvWord0`. -/
theorem render_toT_none (c : Content) (mk : Marks) (pre : List Ctr) (ctr : Ctr)
    (post : List Ctr) (hcb : c.cb = pre ++ ctr :: post) (hs : mk.sstar = none) :
    (render c mk).flatMap toT = trvWord0 c.dig.1 c.dig.2 pre ctr post (trvTail c mk) := by
  have h1 := toT_cbSyms_unstarred none 0 pre (fun j _ _ => by simp)
  have h2 := toT_cbSyms_unstarred none (pre.length + 1) post (fun j _ _ => by simp)
  rw [Tile.Construction.Chain.Word.render_eq, hcb, cw_cbSyms_append, hs, Nat.zero_add]
  simp only [Tile.Construction.Passes.Out.CarriedWord.cbSyms, List.flatMap_append,
      List.flatMap_cons, h1, h2, toT_cnts,
    Tile.Construction.Chain.Word.tailSyms, trvWord0, trvTail, List.cons_append, List.append_assoc]
  rfl

theorem slot_last (N k j : ℕ) (hj : j + 1 = (chainVals N k).length) :
    slot k j = Tile.Construction.Chain.Word.chainLast k := by
  unfold slot
  rcases chain_shape N k with h | h | h <;> omega

theorem ctrOf_zero : ∀ (pb : List Bool), ctrOf pb 0 = pb.map fun b => (b, false)
  | [] => rfl
  | b :: pb => by simp [ctrOf, ctrOf_zero pb]

theorem spentC_slot (N k j : ℕ) (hs : slot k j < 15) :
    spentC ((seedCB N).getD (slot k j) []) = ctrOf (pbOf N k j) 0 := by
  rw [ctrOf_zero, pbOf, spentC, List.map_map]
  rfl

theorem preCB_succ (N k j : ℕ) (hs : slot k j < 15) :
    preCB N k (j + 1) = preCB N k j ++ [ctrOf (pbOf N k j) 0] := by
  have hl := seedCB_length N
  have hd : j < ((seedCB N).drop (sTarget k)).length := by
    simp only [List.length_drop, hl]; unfold slot at hs; omega
  rw [← spentC_slot N k j hs, preCB, preCB, List.take_succ_eq_append_getElem hd, List.map_append,
    List.append_assoc, List.getElem_drop, getD_eq_getElem' (by rw [hl]; exact hs)]
  rfl

theorem postCB_succ (N k j : ℕ) (hs : slot k j + 1 < 15) :
    postCB N k j = ctrOf (pbOf N k (j + 1)) (stageVal N k (j + 1)) :: postCB N k (j + 1) := by
  have hs' : slot k (j + 1) < 15 := by unfold slot at hs ⊢; omega
  have hl := seedCB_length N
  rw [← seedCB_slot N k (j + 1) hs', postCB, postCB,
    List.drop_eq_getElem_cons (by rw [hl]; exact hs), getD_eq_getElem' (by rw [hl]; exact hs')]
  rfl

/-- The block of the first pass of stage `0` is the canonical block. -/
theorem stageCB_first (N k : ℕ) (hs : slot k 0 < 15) :
    stageCB N k 0 (stageVal N k 0) = seedCB N := by
  have hl := seedCB_length N
  rw [stageCB, ← seedCB_slot N k 0 hs, preCB, postCB, List.take_zero, List.map_nil,
    List.append_nil, getD_eq_getElem' (by rw [hl]; exact hs)]
  simp only [slot, Nat.add_zero]
  rw [← List.drop_eq_getElem_cons, List.take_append_drop]

/-- `spend` as take / spent middle / drop. -/
theorem spend_split (l : List Ctr) (lo hi : ℕ) (hlh : lo ≤ hi) (hhi : hi < l.length) :
    Tile.Construction.Chain.Word.spend lo hi l =
      l.take lo ++ ((l.drop lo).take (hi - lo)).map spentC ++
        spentC (l.getD hi []) :: l.drop (hi + 1) := by
  rw [getD_eq_getElem' hhi]
  apply List.ext_getElem
  · simp [Tile.Construction.Chain.Word.length_spend]; omega
  · intro i h1 h2
    simp only [Tile.Construction.Chain.Word.spend, List.getElem_mapIdx]
    by_cases ha : i < lo
    · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
        List.getElem_take]
      simp [show ¬ (lo ≤ i) by omega]
    · by_cases hb : i < hi
      · rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp; omega)]
        simp only [List.getElem_map, List.getElem_take, List.getElem_drop, List.length_take,
          List.length_drop]
        rw [if_pos ⟨by omega, by omega⟩]
        simp only [Tile.Construction.Chain.Word.zeroW, spentC]
        congr 2
        omega
      · rw [List.getElem_append_right (by simp; omega)]
        by_cases hc : i = hi
        · subst hc
          simp only [List.length_append, List.length_take, List.length_map, List.length_drop]
          rw [if_pos ⟨by omega, le_rfl⟩]
          have : i - (min lo l.length + min (i - lo) (l.length - lo)) = 0 := by omega
          simp only [this, List.getElem_cons_zero, Tile.Construction.Chain.Word.zeroW, spentC]
        · have hlen : (l.take lo ++ ((l.drop lo).take (hi - lo)).map spentC).length = hi := by
            simp; omega
          obtain ⟨t, ht⟩ : ∃ t, i - hi = t + 1 := ⟨i - hi - 1, by omega⟩
          simp only [hlen, ht, List.getElem_cons_succ, List.getElem_drop]
          rw [if_neg (by omega)]
          congr 1
          omega

/-- The final block of the last stage is `spend (sTarget k) (chainLast k) (seedCB N)`. -/
theorem stageCB_last (N k j : ℕ) (hj : j + 1 = (chainVals N k).length) :
    preCB N k j ++ ctrOf (pbOf N k j) 0 :: postCB N k j =
      Tile.Construction.Chain.Word.spend (sTarget k) (Tile.Construction.Chain.Word.chainLast k)
          (seedCB N) := by
  have hs : slot k j < 15 := slot_lt N k j (by omega)
  have hlast := slot_last N k j hj
  have hl := seedCB_length N
  rw [spend_split _ _ _ (by rw [← hlast]; unfold slot; omega) (by rw [hl, ← hlast]; exact hs),
    ← hlast, ← spentC_slot N k j hs, preCB, postCB]
  simp only [slot, Nat.add_sub_cancel_left, List.append_assoc]

/-- **StageWord.** -/
theorem stageWord_eq (c : Content) (mk : Marks) (N k j q : ℕ)
    (hj : j < (chainVals N k).length) :
    stageWord c mk N k j q =
      true :: symBits ((stageOf c mk N k j).word (stageVal N k j - q)) := by
  have hs := slot_lt N k j hj
  unfold stageWord
  rw [← symBits_toT, render_toT_star _ _ (preCB N k j) (ctrOf (pbOf N k j) (stageVal N k j - q))
    (postCB N k j) rfl (by simp [preCB_length N k j hs]), trvTail_eq]
  rfl

/-- The first TRAVEL word of chain `k` is LIFT₁'s output word (§1.3). -/
theorem stageWord_first (c : Content) (mk : Marks) (N k : ℕ) (hcb : c.cb = seedCB N) :
    stageWord c mk N k 0 0 = true :: bits (render c { mk with sstar := some (sTarget k) }) := by
  have hs : slot k 0 < 15 := slot_lt N k 0 (by rcases chain_shape N k with h | h | h <;> omega)
  unfold stageWord
  rw [Nat.sub_zero, stageCB_first N k hs, ← hcb]
  rfl

/-- **W4, decrement pass.** On pass `q < V_j` of stage `j` the installed TRAVEL engine (mode
`modeAt V_j q = D`) writes the word of pass `q + 1` and ends with `contD` (`V_j - q - 1 ≠ 0`)
or `contT`. -/
theorem travel_step (c : Content) (mk : Marks) (N k j q : ℕ) (hj : j < (chainVals N k).length)
    (hq : q < stageVal N k j) :
    Engine.output (.travel (modeAt (stageVal N k j) q)) (stageWord c mk N k j q) =
        stageWord c mk N k j (q + 1) ∧
      finalKey (Engine.finalState (.travel (modeAt (stageVal N k j) q))
          (stageWord c mk N k j q)) =
        some (.live (if stageVal N k j - q - 1 ≠ 0 then .contD else .contT)) := by
  set S := stageOf c mk N k j
  set V := stageVal N k j
  have hS : StageOK S V := stageOK_canonical c mk N k j hj
  obtain ⟨hkey, hout⟩ := Tile.Construction.Travel.RouteOK.leg_keys_table
      Tile.Construction.Travel.TrvCodebook.codebook S V hS q hq
  have h0 := Tile.Construction.Travel.RouteOK.leg_run S V hS q hq.le
  have h1 := Tile.Construction.Travel.RouteOK.leg_run S V hS (q + 1) hq
  rw [h0, h1] at hout
  rw [Tile.Construction.Travel.RouteOK.tableKey, h0] at hkey
  obtain ⟨eo, ef⟩ := engine_travel_eq_tRun (modeAt V q) (stageWord c mk N k j q)
  rw [eo, ef, stageWord_eq c mk N k j q hj, stageWord_eq c mk N k j (q + 1) hj]
  exact ⟨hout, hkey⟩

/-- **W4, exit to the next stage.** On pass `q = V_j` of a non-final stage `j` the engine (mode
`T`) writes the first word of stage `j + 1` and ends with `exitKey pk true`
(`nextD`/`delayD`/`tdmD`), `pk` the program key of the slot. -/
theorem travel_exit (c : Content) (mk : Marks) (N k j : ℕ) (hj : j + 1 < (chainVals N k).length)
    (pk : PK) (hpk : prog (slot k j + 1) = some pk) (htdn : pk.isTdn = false) :
    Engine.output (.travel (modeAt (stageVal N k j) (stageVal N k j)))
        (stageWord c mk N k j (stageVal N k j)) = stageWord c mk N k (j + 1) 0 ∧
      finalKey (Engine.finalState (.travel (modeAt (stageVal N k j) (stageVal N k j)))
          (stageWord c mk N k j (stageVal N k j))) = some (.live (exitKey pk true)) := by
  have hj' : j < (chainVals N k).length := by omega
  have hs := slot_lt N k j hj'
  have hs1 : slot k j + 1 < 15 := by
    have := slot_lt N k (j + 1) hj; unfold slot at this ⊢; omega
  set S := stageOf c mk N k j
  set V := stageVal N k j
  have hS : StageOK S V := stageOK_canonical c mk N k j hj'
  have hpre : S.pre.length = slot k j := preCB_length N k j hs
  have hpost : S.post = ctrOf (pbOf N k (j + 1)) (stageVal N k (j + 1)) :: postCB N k (j + 1) :=
    postCB_succ N k j hs1
  obtain ⟨hkey, hout⟩ := Tile.Construction.Travel.RouteOK.leg_exit_move_table
      Tile.Construction.Travel.TrvCodebook.codebook S V hS
    pk _ _ hpost (by rw [hpre]; exact hpk) htdn
  have h0 := Tile.Construction.Travel.RouteOK.leg_run S V hS V le_rfl
  rw [h0] at hout
  rw [Tile.Construction.Travel.RouteOK.tableKey, h0] at hkey
  have hnz : anyW (ctrOf (pbOf N k (j + 1)) (stageVal N k (j + 1))) = true := by
    have hs' : slot k (j + 1) < 15 := slot_lt N k (j + 1) hj
    have hlt : stageVal N k (j + 1) < 2 ^ (pbOf N k (j + 1)).length :=
      (stageOK_canonical c mk N k (j + 1) hj).fits
    rw [Tile.Construction.Travel.RouteOK.anyW_ctrOf _ _ hlt]
    simpa using (stageVal_pos N k (j + 1) hj).ne'
  rw [hnz] at hkey
  obtain ⟨eo, ef⟩ := engine_travel_eq_tRun (modeAt V V) (stageWord c mk N k j V)
  rw [eo, ef, stageWord_eq c mk N k j V hj', stageWord_eq c mk N k (j + 1) 0 hj, Nat.sub_zero]
  refine ⟨?_, hkey⟩
  rw [hout]
  show true :: symBits (trvWord c.dig.1 c.dig.2 (preCB N k j ++ [ctrOf (pbOf N k j) 0]) _ _ _) = _
  rw [← preCB_succ N k j hs]
  rfl

/-- **W4, the last exit.** On pass `q = V_j` of the last stage the engine (mode `T`) erases the
star and writes `render (spentContent k c) {mk with sstar := none}` (every working digit of the
chain's slots spent), ending with the TDN key `exitKey pk false`. -/
theorem travel_last (c : Content) (mk : Marks) (N k j : ℕ) (hcb : c.cb = seedCB N)
    (hj : j + 1 = (chainVals N k).length)
    (pk : PK) (hpk : prog (slot k j + 1) = some pk) (htdn : pk.isTdn = true) :
    Engine.output (.travel (modeAt (stageVal N k j) (stageVal N k j)))
        (stageWord c mk N k j (stageVal N k j)) =
        true :: bits (render (Tile.Construction.Chain.Word.spentContent k c)
            { mk with sstar := none }) ∧
      finalKey (Engine.finalState (.travel (modeAt (stageVal N k j) (stageVal N k j)))
          (stageWord c mk N k j (stageVal N k j))) = some (.live (exitKey pk false)) := by
  have hj' : j < (chainVals N k).length := by omega
  have hs := slot_lt N k j hj'
  set S := stageOf c mk N k j
  set V := stageVal N k j
  have hS : StageOK S V := stageOK_canonical c mk N k j hj'
  have hpre : S.pre.length = slot k j := preCB_length N k j hs
  have hrun := Tile.Construction.Travel.RouteOK.term_pass_tdn S.x S.y S.pre (ctrOf S.pb 0) S.post
      S.tl pk
    hS.pre_lt (Tile.Construction.Travel.RouteOK.anyW_ctrOf_zero _) (by rw [hpre]; exact hpk) htdn
        hS.tail
  have hmT : modeAt V V = .T := by simp [modeAt]
  obtain ⟨hout, hkey⟩ := Tile.Construction.Travel.RouteOK.table_pass
      Tile.Construction.Travel.TrvCodebook.codebook .T
    (S.word 0) (exitKey pk false) (by rw [Tile.Construction.Travel.RouteOK.Stage.word, hrun])
  obtain ⟨eo, ef⟩ := engine_travel_eq_tRun (modeAt V V) (stageWord c mk N k j V)
  rw [eo, ef, stageWord_eq c mk N k j V hj', Nat.sub_self, hmT]
  refine ⟨?_, hkey⟩
  have hcb' : (Tile.Construction.Chain.Word.spentContent k c).cb = S.pre ++ ctrOf S.pb 0 ::
      S.post := by
    simp only [Tile.Construction.Chain.Word.spentContent, hcb]
    exact (stageCB_last N k j hj).symm
  rw [hout, Tile.Construction.Travel.RouteOK.Stage.word, hrun]
  show true :: symBits (trvWord0 S.x S.y S.pre (ctrOf S.pb 0) S.post S.tl) = _
  rw [← symBits_toT, render_toT_none _ _ S.pre (ctrOf S.pb 0) S.post hcb' rfl]
  have ht : trvTail (Tile.Construction.Chain.Word.spentContent k c) { mk with sstar := none } =
      trvTail c mk :=
    trvTail_eq c mk _ _
  rw [ht]
  rfl

end Tile.Construction.Travel.Word



end

-- source: Tile.Construction.Intake.OutHeight
section

set_option autoImplicit false

namespace Tile.Construction.Intake.OutHeight

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.ATAM.R5Service (Macro Side Cell Tile3)

open Tile.Construction.Prefix.Q6serGen

open Tile.Construction.Chain.Chain

open Tile.Construction.Probe.Reset

open Tile.Construction.Probe.ScheduleIdx

open Tile.Construction.Probe.Word (val rowWord probeWord)

open Tile.Construction.Probe.RowFrame (rowParity probeTail)

open Tile.Construction.Model.PayloadScale (r5C r5M)

open Tile.Construction.Seed.MacroSeedWord (seedProbe)

open Tile.Construction.Model.ServiceInstallLayout (slice incoming opp)

open Tile.Construction.Chain.Footprint

open Tile.Construction.Chain.RetentionHome (Leg Lz hz)

open Tile.Construction.Chain.RetentionCommit (at_ InCube)

open Tile.Construction.Model.Scale (Pt rot rot1)

/-- Every chain template cell has height at most `11`: the template lies in the box of its
turning points (`Tile.Construction.Chain.TemplateBoxes.chainTmpl_box`), whose top height is at most
`11`. -/
theorem chainTmpl_z_le (kind : CKind) :
    (chainTmpl kind).all (fun e => decide (e.2.2.1 ≤ (11 : ℤ))) = true :=
  List.all_eq_true.mpr fun e he => by
    have h := Tile.Construction.Chain.TemplateBoxes.chainTmpl_box kind e he
    cases kind <;>
      simp only [Tile.Construction.Chain.TemplateBoxes.InChainBox,
          Tile.Construction.Chain.TemplateBoxes.chainLo,
        Tile.Construction.Chain.TemplateBoxes.chainHi, Entry.cell] at h <;>
      exact decide_eq_true (by omega)

/-- The reset tail has height at most `5` (`resetTail_cells`). -/
theorem resetTail_z_le (p : Parity) :
    (resetTail p).all (fun e => decide (e.2.2.1 ≤ (11 : ℤ))) = true :=
  List.all_eq_true.mpr fun e he => by
    obtain ⟨-, -, -, -, -, h⟩ := resetTail_cells he
    exact decide_eq_true (by omega)

/-- The reset column has height at most `9` (`colT_cells`). -/
theorem resetColumn_z_le (p : Parity) (first : Bool) :
    (colT p first).all (fun e => decide (e.2.2.1 ≤ (11 : ℤ))) = true :=
  List.all_eq_true.mpr fun e he => by
    obtain ⟨-, -, -, -, -, h⟩ := colT_cells he
    exact decide_eq_true (by omega)

/-- The reset head has height at most `11` (`resetHead_cells`). -/
theorem resetHead_z_le (p : Parity) :
    (resetHead p).all (fun e => decide (e.2.2.1 ≤ (11 : ℤ))) = true :=
  List.all_eq_true.mpr fun e he => by
    obtain ⟨-, -, -, -, -, h⟩ := resetHead_cells he
    exact decide_eq_true h

theorem resetColumns_z_le (p : Parity) (n : ℕ) (s : Bool)
    (word : List Bool) (e : IdxEntry)
    (he : e ∈ resetColumnsIdx p n s word) : e.1.2.2 ≤ 11 := by
  change e ∈ passKeys (fun _ _ => false)
    (fun s _ => shiftEntries (col (-(n : ℤ))) ((colT p s).map entryIdx))
    (fun j => col j) s word at he
  obtain ⟨j, hj, s', b', t, ht, rfl⟩ :=
    mem_passKeys _ _ _ s word e he
  simp only [shiftEntries, List.map_map, Function.comp_def, List.mem_map] at ht
  obtain ⟨u, hu, rfl⟩ := ht
  have hb := List.all_eq_true.mp (resetColumn_z_le p s') u hu
  simp only [decide_eq_true_eq] at hb
  simpa only [addKey, col, entryIdx, Entry.cell, zero_add] using hb

theorem reset_z_le (p : Parity) (n : ℕ) (e : IdxEntry)
    (he : e ∈ resetIdx p n) : e.1.2.2 ≤ 11 := by
  simp only [resetIdx, List.mem_append] at he
  rcases he with (hTail | hCols) | hHead
  · simp only [List.mem_map] at hTail
    obtain ⟨u, hu, rfl⟩ := hTail
    have hb := List.all_eq_true.mp (resetTail_z_le p) u hu
    simp only [decide_eq_true_eq] at hb
    simpa only [entryIdx, Entry.cell] using hb
  · exact resetColumns_z_le p n true (List.replicate (n + 1) false) e hCols
  · simp only [shiftEntries, List.map_map, Function.comp_def, List.mem_map] at hHead
    obtain ⟨u, hu, rfl⟩ := hHead
    have hb := List.all_eq_true.mp (resetHead_z_le p) u hu
    simp only [decide_eq_true_eq] at hb
    simpa only [addKey, col, entryIdx, Entry.cell, zero_add] using hb

end Tile.Construction.Intake.OutHeight



end

-- source: Tile.Construction.Probe.TailSim
section

set_option autoImplicit false

namespace Tile.Construction.Probe.TailSim

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Driver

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

/-- Each continuing generation lies inside every later entry schedule. -/
theorem round_sub_entry (S : System 3 String) (s : Fin 4) (C M : ℕ) (ds : List Bool) :
    ∀ j k, k < j → ∀ pl ∈ Tile.Construction.Probe.TailSchedule.roundScheduleS S s C M ds k,
      pl ∈ Tile.Construction.Probe.TailSchedule.entryScheduleS S s C M ds j
  | 0, k, h => absurd h (Nat.not_lt_zero k)
  | j + 1, k, h => by
    intro pl hpl
    simp only [Tile.Construction.Probe.TailSchedule.entryScheduleS, List.mem_append]
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with h | rfl
    · exact Or.inl (round_sub_entry S s C M ds j k h pl hpl)
    · exact Or.inr hpl

/-- A probe row at most the terminal generation is part of the complete chronology. -/
theorem probe_mem_completeS (S : System 3 String) (s : Fin 4) (C M : ℕ) (ds : List Bool) (k : ℕ)
    (hk : k < Tile.Construction.Probe.Word.val ds + 1) (pl : S.Placement)
    (hpl : pl ∈ (Tile.Construction.Prefix.ProbeTailDrivers.rowDriverS s C M ds k).passSchedule S
      Tile.Construction.Prefix.ProbeState.State.head (Tile.Construction.Probe.Word.probeWord
          (Tile.Construction.Probe.Word.rowWord ds k))) :
    pl ∈ Tile.Construction.Probe.TailSchedule.completeScheduleS S s C M ds := by
  unfold Tile.Construction.Probe.TailSchedule.completeScheduleS
  rcases Nat.lt_succ_iff_lt_or_eq.mp hk with h | rfl
  · refine List.mem_append_left _ (round_sub_entry S s C M ds _ k h pl ?_)
    unfold Tile.Construction.Probe.TailSchedule.roundScheduleS
    exact List.mem_append_left _ hpl
  · exact List.mem_append_right _ hpl

/-- A reset below the terminal generation is part of the complete chronology. -/
theorem reset_mem_completeS (S : System 3 String) (s : Fin 4) (C M : ℕ) (ds : List Bool) (k : ℕ)
    (hk : k < Tile.Construction.Probe.Word.val ds) (pl : S.Placement)
    (hpl : pl ∈ Tile.Construction.Prefix.ProbeTailDrivers.resetScheduleAtS S
        (Tile.Construction.Probe.RowFrame.rowOffset C M ds k) s
      (Tile.Construction.Probe.RowFrame.rowParity k) (Tile.Construction.Probe.RowFrame.probeTail ds
          k).length) :
    pl ∈ Tile.Construction.Probe.TailSchedule.completeScheduleS S s C M ds := by
  unfold Tile.Construction.Probe.TailSchedule.completeScheduleS
  refine List.mem_append_left _ (round_sub_entry S s C M ds _ k hk pl ?_)
  unfold Tile.Construction.Probe.TailSchedule.roundScheduleS
  exact List.mem_append_right _ hpl

section Ret

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Return.RetNativeJ

open Tile.Construction.Return.Generated

open Tile.Construction.Return.WinnerReturnForced

open Tile.Construction.Model.ServiceInstallLayout (incoming opp destination_incoming gX gY rotSide)

open Tile.Construction.Chain.RetentionHome (Lz hz)

open Tile.Construction.Chain.RetentionCommit (at_)

open Tile.Construction.Prefix.ReaderRetFrame (retBase)

/-- `Tile.Construction.Return.RetResidue.retLane_claim` with the explicit race centre. -/
theorem retLane_claim_at (n : ℕ) {C M m : ℕ} (hC : (C : ℤ) + 2 = Lz n) (hm : (m : ℤ) = hz n)
    (b : Position 2) (s : Fin 4) :
    (Tile.Construction.Return.RetResidue.retLane n b s (retBase C M)).ρ (claimPos (M + 1) m) =
      at_ n (Tile.Construction.Encoding.GridLayout.slice.embed b) (0, 0, -14) := by
  show Tile.Construction.Intake.Lane.laneCell n (incoming b s) _ = _
  unfold Tile.Construction.Intake.Lane.laneCell Tile.Construction.Intake.Lane.lanePt
  rw [(destination_incoming b s).1]
  congr 1
  rw [← Tile.Construction.Return.RetResidue.rotSide_vertical (incoming b s).2]
  congr 1
  simp only [claimPos, retBase, Position.translate, cellPos, addCell, aAnchor, claimCell,
    claimEntry, Entry.cell, gX, gY, Pi.add_apply, Tile.Construction.Return.Generated.pos,
    Tile.Checker.TreeStock.pos, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp only; push_cast; linarith
  · simp only; linarith
  · simp only; norm_num

/-- `Tile.Construction.Return.RetResidue.retLane_eq_retFrame` with the explicit race centre. -/
theorem retLane_eq_retFrame_at (n : ℕ) {C M m : ℕ} (hC : (C : ℤ) + 2 = Lz n)
    (hm : (m : ℤ) = hz n) (b : Position 2) (s : Fin 4) (p : Position 3) :
    (Tile.Construction.Return.RetResidue.retLane n b s (retBase C M)).ρ p =
      (retFrame (at_ n (Tile.Construction.Encoding.GridLayout.slice.embed b) (0, 0, -14)) 2 s
          (M + 1) m).ρ p := by
  have hp : p = Position.translate (p - claimPos (M + 1) m) (claimPos (M + 1) m) := by
    simp [Position.translate]
  conv_lhs => rw [hp, (Tile.Construction.Return.RetResidue.retLane n b s (retBase C M)).lin,
      retLane_claim_at n hC hm b s]
  show Position.translate ((Tile.Construction.Family.FamNativeIntake.laneFrame n (incoming b s)).L
      (p - claimPos (M + 1) m)) _ =
    Position.translate _ (rotP 2 s p - rotP 2 s (claimPos (M + 1) m))
  have hL : (Tile.Construction.Family.FamNativeIntake.laneFrame n (incoming b s)).L = rotP 2 s :=
      Tile.Construction.Return.RetResidue.lane_rotP s
  rw [hL]
  have hadd := rotP_add 2 s (p - claimPos (M + 1) m) (claimPos (M + 1) m)
  rw [sub_add_cancel] at hadd
  rw [hadd]
  simp only [Position.translate]
  abel

theorem hC_r5 (n : ℕ) : ((Tile.Construction.Model.PayloadScale.r5C n : ℕ) : ℤ) + 2 = Lz n := by
  have := Tile.Construction.Model.PayloadScale.r5C_add_two n
  unfold Lz
  omega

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

open Tile.Construction.Intake.ReceiverCube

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

theorem at_inj (n : ℕ) (D : Position 3) {w w' : Tile.Construction.Model.Scale.Pt}
    (h : at_ n D w = at_ n D w') :
    w = w' := by
  rw [← Tile.Construction.Model.ServiceModel.centred_at n D w, h,
      Tile.Construction.Model.ServiceModel.centred_at]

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

/-- The claim site is the centred point `(0,0,-14)`. -/
theorem claim_at (context : ReceiverContext code) :
    (ReceiverRole.move (hcode := hcode) (hseed := hseed) (context := context) .claim).1 =
      at_ code.tiles.length (Tile.Construction.Encoding.GridLayout.slice.embed context.receiver)
          (0, 0, -14) :=
  context_centre_at context

end

end Tile.Construction.Intake.Bands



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

-- source: Tile.Construction.Passes.Out.OutgoingParity
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Out.OutgoingParity

open Tile.Checker.TreeStock

open Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Passes.Delay.Generation

open Tile.Construction.Passes.Delay.Control (Parity uniformLaunch)

theorem oddB_add (a b : ℕ) : oddB (a + b) = xor (oddB a) (oddB b) := by
  unfold oddB
  rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
  rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;>
  simp [Nat.add_mod, ha, hb]

theorem oddB_succ (m : ℕ) : oddB (m + 1) = !oddB m := by
  rw [oddB_add]; cases oddB m <;> rfl

@[simp] theorem toBool_ofBool (b : Bool) : (Parity.ofBool b).toBool = b := by
  cases b <;> rfl

@[simp] theorem flip_flip (p : Parity) : p.flip.flip = p := by
  cases p <;> rfl

/-- **UNIFORM relaunch.**  The final DELAY deposit relaunches TRAVEL at the
entry parity. -/
theorem delayNew_launch (run : DelayRun) {phase : ℕ} {b f : Bool}
    (hk : run.key = .deposit phase b f true) (hw : Stoppable run.original.bits)
    (hg : run.generation ≤ lastGeneration run.original.bits) :
    uniformLaunch run.parity phase = run.entryParity := by
  have hG : run.generation = lastGeneration run.original.bits := by
    rcases Nat.lt_or_eq_of_le hg with hlt | heq
    · exfalso
      obtain ⟨ph, hph⟩ := (Tile.Construction.Passes.Delay.Word.stage_stop _ hw.1 hw.2).1 _ hlt
      rw [← run_key_eq, hk] at hph
      rcases hph with h | ⟨_, _, h⟩ <;> cases h
    · exact heq
  have hk' := key_last run hw hG
  rw [hk] at hk'
  injection hk' with hph
  have hmod : lastGeneration run.original.bits % 32 % 2 =
      lastGeneration run.original.bits % 2 := Nat.mod_mod_of_dvd _ (by decide)
  unfold uniformLaunch DelayRun.parity
  rw [hph, hmod, hG]
  rcases Nat.mod_two_eq_zero_or_one (lastGeneration run.original.bits) with h | h <;>
    simp [h]

end Tile.Construction.Passes.Out.OutgoingParity



end

-- source: Tile.Construction.Passes.Out.OutgoingFrames
section

set_option autoImplicit false

noncomputable section

namespace Tile.Construction.Passes.Out.OutgoingFrames

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Chain.RetentionHome (vec place Leg)

open Tile.Construction.Model.Scale (Pt)

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator

theorem vec_ptOf (p : Position 3) : vec (ptOf p) = p := by
  funext k; fin_cases k <;> rfl

theorem rot_add (a b : Pt) (s : ℕ) :
    Tile.Construction.Model.Scale.rot (a.1 + b.1, a.2.1 + b.2.1, a.2.2 + b.2.2) s =
      ((Tile.Construction.Model.Scale.rot a s).1 + (Tile.Construction.Model.Scale.rot b s).1,
          (Tile.Construction.Model.Scale.rot a s).2.1 + (Tile.Construction.Model.Scale.rot b s).2.1,
        (Tile.Construction.Model.Scale.rot a s).2.2 + (Tile.Construction.Model.Scale.rot b
            s).2.2) := by
  have h : s % 4 = 0 ∨ s % 4 = 1 ∨ s % 4 = 2 ∨ s % 4 = 3 := by omega
  obtain ⟨x, y, z⟩ := a
  obtain ⟨x', y', z'⟩ := b
  unfold Tile.Construction.Model.Scale.rot
  rcases h with h | h | h | h <;> rw [h] <;> refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
    simp [Tile.Construction.Model.Scale.rot1] <;> ring

theorem rot_rot (u : Pt) (j s : ℕ) :
    Tile.Construction.Model.Scale.rot (Tile.Construction.Model.Scale.rot u j) s =
        Tile.Construction.Model.Scale.rot u (j + s) := by
  unfold Tile.Construction.Model.Scale.rot
  rw [← Function.iterate_add_apply]
  have hp : ∀ m, Tile.Construction.Model.Scale.rot1^[m] u =
      Tile.Construction.Model.Scale.rot1^[m % 4] u := by
    intro m
    obtain ⟨x, y, z⟩ := u
    conv_lhs => rw [← Nat.mod_add_div m 4]
    rw [Function.iterate_add_apply]
    have h4 : ∀ q, Tile.Construction.Model.Scale.rot1^[4 * q] (x, y, z) = (x, y, z) := by
      intro q
      induction q with
      | zero => rfl
      | succ q ih =>
        rw [show 4 * (q + 1) = 4 + 4 * q by ring, Function.iterate_add_apply, ih]
        simp [Tile.Construction.Model.Scale.rot1]
    rw [h4]
  rw [hp (s % 4 + j % 4), Nat.add_comm (s % 4), ← Nat.add_mod]

/-- The block placement is affine. -/
theorem place_add (n : ℕ) (b : Position 3) (s : ℕ) (a c : Pt) :
    place n b s (a.1 + c.1, a.2.1 + c.2.1, a.2.2 + c.2.2) =
      Position.translate (place n b s a) (vec (Tile.Construction.Model.Scale.rot c s)) := by
  funext k
  simp only [place, Position.translate, Pi.add_apply, rot_add]
  fin_cases k <;> simp [vec] <;> ring

/-- **A leg frame places a local point at its chain-leg cell.** -/
theorem legFrame_place (n : ℕ) (b : Position 3) (s : ℕ) (ℓ : Leg) (i : ℤ) (p : Position 3) :
    (legFrame n b s ℓ i).place p = place n b s (ℓ.place i (ptOf p)) := by
  have hsplit : ℓ.place i (ptOf p) =
      ((ℓ.place i (0, 0, 0)).1 + (Tile.Construction.Model.Scale.rot (ptOf p) ℓ.j).1,
        (ℓ.place i (0, 0, 0)).2.1 + (Tile.Construction.Model.Scale.rot (ptOf p) ℓ.j).2.1,
        (ℓ.place i (0, 0, 0)).2.2 + (Tile.Construction.Model.Scale.rot (ptOf p) ℓ.j).2.2) := by
    unfold Leg.place
    simp only [add_zero]
    rw [show (ℓ.ox + (ptOf p).1, ℓ.y + 17 * i + (ptOf p).2.1, ℓ.z + ℓ.dz * i + (ptOf p).2.2) =
      ((ℓ.ox, ℓ.y + 17 * i, ℓ.z + ℓ.dz * i).1 + (ptOf p).1,
        (ℓ.ox, ℓ.y + 17 * i, ℓ.z + ℓ.dz * i).2.1 + (ptOf p).2.1,
        (ℓ.ox, ℓ.y + 17 * i, ℓ.z + ℓ.dz * i).2.2 + (ptOf p).2.2) from rfl, rot_add]
    simp only
    ring_nf
  have hv : vec (Tile.Construction.Model.Scale.rot (Tile.Construction.Model.Scale.rot (ptOf p) ℓ.j)
      s) =
      (Tile.Construction.Native.QT.rhoPow ((ℓ.j + s) % 4)).rotatePosition p := by
    rw [rot_rot, vec_rot, vec_ptOf]
  rw [hsplit, place_add, hv]
  rfl

section Root

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root)

/-- **Next pass of a leg**: shifting a pass frame by `(0, 17k, dz·k)` gives pass `i + k`. -/
theorem legFrame_advance (n : ℕ) (b : Position 3) (s : ℕ) (ℓ : Leg) (i k : ℤ) :
    (legFrame n b s ℓ i).shift (Tile.Checker.TreeStock.pos 0 (17 * k) (ℓ.dz * k)) =
      legFrame n b s ℓ (i + k) := by
  refine eq_legFrame (fun p => ?_) rfl
  rw [Tile.Construction.Dispatch.Cube.shift_place, legFrame_place]
  congr 1
  simp only [Leg.place, ptOf, Pi.add_apply]
  congr 2 <;> simp [Tile.Checker.TreeStock.pos] <;> ring

/-- **A leg seam with the same rotation**: the frame after pass `i` of `ℓ`, shifted by
`v`, is pass `0` of `ℓ'`. -/
theorem legFrame_seam (n : ℕ) (b : Position 3) (s : ℕ) {ℓ ℓ' : Leg} (i : ℤ) (v : Position 3)
    (hj : ℓ'.j = ℓ.j) (hT : ℓ'.T = ℓ.T) (hx : ℓ.ox + v 0 = ℓ'.ox)
    (hy : ℓ.y + 17 * i + v 1 = ℓ'.y) (hz : ℓ.z + ℓ.dz * i + v 2 = ℓ'.z) :
    (legFrame n b s ℓ i).shift v = legFrame n b s ℓ' 0 := by
  refine eq_legFrame (fun p => ?_) (by rw [hj]; rfl)
  rw [Tile.Construction.Dispatch.Cube.shift_place, legFrame_place]
  congr 1
  simp only [Leg.place, ptOf, Pi.add_apply, hj, hT, ← hx, ← hy, ← hz]
  congr 2 <;> simp <;> ring

/-- **A DELAY turn**: the turned frame `⟨F₀.place K, 1 + F₀.turn⟩` of a pass-0 leg frame
is pass 0 of the next leg, turned once more, when the seam point matches. -/
theorem legFrame_turn (n : ℕ) (b : Position 3) (s : ℕ) {ℓ ℓ' : Leg} (K : Position 3)
    (hj : ℓ'.j = ℓ.j + 1) (ho : ℓ.place 0 (ptOf K) = ℓ'.place 0 (0, 0, 0)) :
    (⟨(legFrame n b s ℓ 0).place K, 1 + (legFrame n b s ℓ 0).turn⟩ : NativeFrame) =
      legFrame n b s ℓ' 0 := by
  apply frame_ext
  · show (legFrame n b s ℓ 0).place K = place n b s (ℓ'.place 0 (0, 0, 0))
    rw [legFrame_place, ho]
  · apply Fin.ext
    simp only [legFrame, Fin.val_add, hj]
    show (1 % 4 + (ℓ.j + s) % 4) % 4 = (ℓ.j + 1 + s) % 4
    omega

section Seams

variable (n : ℕ)

local notation "L" => Tile.Construction.Chain.RetentionHome.Lz n

/-- A DELAY run entered at pass 0 of a `dz = 0` leg is at pass `generation` of it. -/
theorem delay_frame (run : Tile.Construction.Passes.Out.OutgoingSource.DelayRun) {b : Position 3}
    {s : ℕ} {ℓ : Leg}
    (hF : run.entryFrame = legFrame n b s ℓ 0) (hdz : ℓ.dz = 0) :
    run.frame = legFrame n b s ℓ run.generation := by
  have h := legFrame_advance n b s ℓ 0 run.generation
  rw [hdz, zero_mul, zero_add] at h
  rw [← h, ← hF]
  rfl

/-- **TurnSeam**: a DELAY run entered at pass 0 of `ℓ` turns into pass 0 of `ℓ'`. -/
theorem delay_turn (run : Tile.Construction.Passes.Out.OutgoingSource.DelayRun) {b : Position 3}
    {s : ℕ} {ℓ ℓ' : Leg}
    (hF : run.entryFrame = legFrame n b s ℓ 0)
    (hL : (run.original.bits.length : ℤ) = Tile.Construction.Chain.RetentionHome.Lz n)
        (hj : ℓ'.j = ℓ.j + 1)
    (ho : ℓ.place 0 (ptOf (turnPoint n)) = ℓ'.place 0 (0, 0, 0)) :
    run.turnedFrame = legFrame n b s ℓ' 0 := by
  rw [← legFrame_turn n b s (turnPoint n) hj ho, ← hF]
  unfold Tile.Construction.Passes.Out.OutgoingSource.DelayRun.turnedFrame turnPoint
  rw [hL]

end Seams

end Root

end Tile.Construction.Passes.Out.OutgoingFrames



end

end

-- source: Tile.Construction.Intake.OwnIntakeRet
section

set_option autoImplicit false

namespace Tile.Construction.Intake.OwnIntakeRet

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Intake.ReceiverCube

open Tile.Construction.Intake.Bands (place_eq_at at_inj claim_at rotP_flat)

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

/-- The claim (decoder centre) is the lane point `(32L+17, 17h+56, -14)`. -/
theorem claim_lane (context : ReceiverContext code) :
    (ReceiverRole.move (hcode := hcode) (hseed := hseed) (context := context) .claim).1 =
      context.place ![32 * Lz code.tiles.length + 17, 17 * hz code.tiles.length + 56, -14] := by
  rw [claim_at, place_eq_at]
  have h : ((gX code.tiles.length +
      (![32 * Lz code.tiles.length + 17, 17 * hz code.tiles.length + 56, -14] : Position 3) 0 + 1,
      gY code.tiles.length +
        (![32 * Lz code.tiles.length + 17, 17 * hz code.tiles.length + 56, -14] : Position 3) 1 - 1,
      (![32 * Lz code.tiles.length + 17, 17 * hz code.tiles.length + 56, -14] : Position 3) 2) :
        Tile.Construction.Model.Scale.Pt) = (0, 0, -14) := by
    simp only [gX, gY, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only <;> ring
  rw [h, Tile.Construction.Return.RetResidue.rotSide_vertical]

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

/-- A RET site is the lane point of a native RET walk cell. -/
theorem ret_site (context : ReceiverContext code)
    (index : Fin (context.retMoves hcode hseed).length) :
    ∃ en ∈ walk (Tile.Construction.Model.PayloadScale.r5M code.tiles.length + 1)
        (Tile.Construction.Model.Scale.heightR5 code.tiles.length),
      (ReceiverRole.move (hcode := hcode) (hseed := hseed) (context := context) (.ret index)).1 =
        context.place (Position.translate
          (retBase (Tile.Construction.Model.PayloadScale.r5C code.tiles.length)
              (Tile.Construction.Model.PayloadScale.r5M code.tiles.length))
          (Tile.Construction.Return.Generated.cellPos en.cell)) := by
  show ∃ en ∈ _, ((context.retMoves hcode hseed).get index).1 = _
  obtain ⟨m,hm,hmeq⟩ : ∃ m ∈ context.retMoves hcode hseed, m =
      (context.retMoves hcode hseed).get index :=
    ⟨_,List.get_mem _ _,rfl⟩
  rw [← hmeq]
  unfold ReceiverContext.retMoves at hm
  simp only [schedR, mv, List.map_map, List.mem_map] at hm
  obtain ⟨en,hen,rfl⟩ := hm
  simp only [Function.comp_apply, Tile.Construction.Passes.Choice.mapMoveR, decodeEntry]
  simp only [ReceiverContext.retWidth, ReceiverContext.M, ReceiverContext.height,
    receiverM_eq, receiverHeight_eq] at hen ⊢
  unfold ReceiverContext.retFrame
  simp only [ReceiverContext.retWidth, ReceiverContext.M, ReceiverContext.height,
    receiverM_eq, receiverHeight_eq]
  rw [context_centre_at, ← retLane_eq_retFrame_at code.tiles.length (hC_r5 code.tiles.length) rfl]
  exact ⟨en, hen, rfl⟩

/-- A CD site is the lane point of a C′/D′ cell. -/
theorem cd_site (context : ReceiverContext code)
    (index : Fin (context.cdMoves hcode hseed).length) :
    ∃ c ∈ Tile.Construction.Return.CdNativeJ.cellsK (Tile.Construction.Model.PayloadScale.r5C
        code.tiles.length -
        Tile.Construction.Model.PayloadScale.r5M code.tiles.length),
      (ReceiverRole.move (hcode := hcode) (hseed := hseed) (context := context) (.cd index)).1 =
        context.place (Position.translate
          (retBase (Tile.Construction.Model.PayloadScale.r5C code.tiles.length)
              (Tile.Construction.Model.PayloadScale.r5M code.tiles.length))
          (Position.translate (Tile.Construction.Return.CdNativeJ.cdOff
              (Tile.Construction.Model.PayloadScale.r5C code.tiles.length -
            Tile.Construction.Model.PayloadScale.r5M code.tiles.length))
                (Tile.Construction.Passes.Out.BtermLiftJ.P c))) := by
  show ∃ c ∈ _, ((context.cdMoves hcode hseed).get index).1 = _
  obtain ⟨m,hm,hmeq⟩ : ∃ m ∈ context.cdMoves hcode hseed, m =
      (context.cdMoves hcode hseed).get index :=
    ⟨_,List.get_mem _ _,rfl⟩
  rw [← hmeq]
  unfold ReceiverContext.cdMoves at hm
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hm
  obtain ⟨c,hc,hpos⟩ := Tile.Construction.Return.CdNativeJ.cdFull_cell he
  rw [hpos]
  simp only [ReceiverContext.cdWidth, ReceiverContext.C, ReceiverContext.M, receiverC_eq,
    receiverM_eq] at hc ⊢
  unfold ReceiverContext.cdPlace ReceiverContext.retFrame
  simp only [ReceiverContext.retWidth, ReceiverContext.M, ReceiverContext.height,
    ReceiverContext.cdWidth, ReceiverContext.C, receiverC_eq, receiverM_eq, receiverHeight_eq]
  rw [context_centre_at, ← retLane_eq_retFrame_at code.tiles.length (hC_r5 code.tiles.length) rfl]
  exact ⟨c, hc, rfl⟩

/-- RET walk cells. -/
theorem ret_cell_mem {n : ℕ} {en : Tile.Construction.Return.Generated.Entry}
    (hen : en ∈ walk (Tile.Construction.Model.PayloadScale.r5M n + 1)
        (Tile.Construction.Model.Scale.heightR5 n)) :
    en.cell ∈ cellsWA (Tile.Construction.Model.PayloadScale.r5M n + 1)
        (Tile.Construction.Model.Scale.heightR5 n) ++
      cellsWB (Tile.Construction.Model.Scale.heightR5 n) := by
  rw [← walk_cells]
  exact List.mem_map_of_mem (List.mem_append_left _ hen)

/-- Claim and APEX tiles are lane points at `z = -14`, `x ≥ 32L-1`. -/
theorem apexClaim_far (context : ReceiverContext code) (r : ReceiverRole hcode hseed context)
    (hr : (∃ i, r = .apex i) ∨ r = .claim) :
    ∃ q : Position 3, 32 * Lz code.tiles.length - 1 ≤ q 0 ∧ q 2 = -14 ∧
      r.move.1 = context.place q := by
  rcases hr with ⟨i, rfl⟩ | rfl
  · have hoff := Tile.Construction.Native.ZoneTable.apexOff_bounds i
    refine ⟨_, ?_, ?_, apex_lane context i⟩
    · simp only [Matrix.cons_val_zero]; omega
    · rfl
  · refine ⟨_, ?_, ?_, claim_lane context⟩
    · simp only [Matrix.cons_val_zero]; omega
    · rfl

end Ret

section Q6

open Tile.Construction.Prefix.Q6serGen (QState qdelta qInitial qgeom qgeoOf sourceState)

open Tile.Construction.Return.Generated

open Tile.Construction.Return.WinnerReturnForced

end Q6

end

end Tile.Construction.Intake.OwnIntakeRet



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

/-- A quarter turn keeps a centred point with `|x|, |y| < H` and `-H < z < H` in the cube. -/
theorem inCube_rot (H : ℤ) (w : Pt) (s : ℕ) (hx : -H < w.1 ∧ w.1 < H)
    (hy : -H < w.2.1 ∧ w.2.1 < H) (hz : -H ≤ w.2.2 ∧ w.2.2 < H) :
    InCube H (Tile.Construction.Model.Scale.rot w s) := by
  have h : s % 4 = 0 ∨ s % 4 = 1 ∨ s % 4 = 2 ∨ s % 4 = 3 := by omega
  obtain ⟨x, y, z⟩ := w
  unfold Tile.Construction.Model.Scale.rot InCube
  rcases h with h | h | h | h <;> rw [h] <;> simp [Tile.Construction.Model.Scale.rot1]
                                              at hx hy hz ⊢ <;> omega

/-- **DelayCube, the placement half**: every point of the repaired box at an admissible
generation of a DELAY leg lies in the sender cube. -/
theorem delay_leg_cube (n : ℕ) (b : Position 3) (s : ℕ) {ℓ : Leg} (hℓ : ℓ ∈ delayLegs n)
    {g : ℤ} (hg0 : 0 ≤ g) (hg : 17 * g ≤ 32 * Lz n - 16) {u : Pt} (hu : dlyBoxR n u) :
    blockIndex (Tile.Construction.Model.Repr.blockScale n) (place n b s (ℓ.place g u)) = b := by
  rw [Tile.Construction.Chain.RetentionCommit.place_eq_at]
  apply Tile.Construction.Chain.RetentionCommit.blockIndex_at
  obtain ⟨hH, hsc, hL, hh⟩ := Tile.Construction.Chain.RegionOwned.scale_facts n
  obtain ⟨x, y, z⟩ := u
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hu
  simp only at h1 h2 h3 h4 h5 h6
  simp only [delayLegs, List.mem_cons, List.not_mem_nil, or_false] at hℓ
  apply inCube_rot <;> rw [hH] <;>
    rcases hℓ with rfl | rfl | rfl | rfl <;>
    simp [Leg.place, Tile.Construction.Model.Scale.rot, Tile.Construction.Model.Scale.rot1,
        Tile.Construction.Model.Scale.px, Tile.Construction.Chain.Footprint.T31,
      Tile.Construction.Chain.Footprint.T32] <;> omega

section Routes

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Out.OutgoingFrames (ptOf)

end Routes

section Pieces

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Out.OutgoingFrames (ptOf)

open Tile.Construction.Passes.Out.OutgoingSource (SourcePiece DelayRun)

end Pieces

end Tile.Construction.Passes.Delay.Cube



end

end

-- source: Tile.Construction.Intake.OwnIntakeCd
section

set_option autoImplicit false

namespace Tile.Construction.Intake.OwnIntakeCd

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Intake.ReceiverCube

open Tile.Construction.Intake.OwnIntakeRet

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

section CD

open Tile.Construction.Return.CdNativeJ

theorem head_facts : ∀ h ∈ headC,
    (h.1 = -3 ∧ -4 ≤ h.2.1 ∧ h.2.1 ≤ 4 ∧ -2 ≤ h.2.2 ∧ h.2.2 ≤ 0 ∧ (h.2.2 = -2 → h.2.1 ≤ 0)) ∨
      (h.2.2 = 0 ∧ 3 ≤ h.2.1 ∧ h.2.1 ≤ 4 ∧ (h.1 = -2 ∨ h.1 = -1)) := by decide

theorem per_facts : ∀ c ∈ perC, (c.2.1 = 3 ∨ c.2.1 = 4) ∧ -33 ≤ c.1 ∧ c.1 ≤ -1 ∧
    ((c.2.2 = -1 ∧ -32 ≤ c.1) ∨ c.2.2 = 0) := by decide

theorem tail_facts : ∀ c ∈ tailC, c.1 = -1 ∧ c.2.2 = 0 ∧ (c.2.1 = 1 ∨ c.2.1 = 2) := by decide

theorem cdLane_of (K : ℕ) (c : Tile.Construction.Passes.Out.BtermLiftJ.Pt) (hc : c ∈ cellsK K) :
    CdLane K c.1 (17 + c.2.1) c.2.2 := by
  rcases List.mem_append.mp hc with hc | hc
  · obtain ⟨h, hh, rfl⟩ := List.mem_map.mp hc
    have hf := head_facts h hh
    obtain ⟨x, y, z⟩ := h
    simp only [sh, Prod.fst_add, Prod.snd_add, add_zero] at hf ⊢
    rcases hf with ⟨h1, h2, h3, h4, h5, h6⟩ | ⟨h1, h2, h3, h4⟩
    · exact ⟨by omega, by omega, by omega, by omega, by omega, Or.inl ⟨by omega, by omega⟩⟩
    · exact ⟨by omega, by omega, by omega, by omega, by omega,
        Or.inr (Or.inl ⟨by omega, by omega, by omega⟩)⟩
  rcases List.mem_append.mp hc with hc | hc
  · obtain ⟨j, hj1, hj2, c0, hc0, rfl⟩ := mem_persC hc
    have hf := per_facts c0 hc0
    obtain ⟨x, y, z⟩ := c0
    simp only [sh, Prod.fst_add, Prod.snd_add, add_zero] at hf ⊢
    obtain ⟨h1, h2, h3, h4⟩ := hf
    have hj : (j : ℤ) ≤ K := by exact_mod_cast hj2
    have hj1' : (1 : ℤ) ≤ j := by exact_mod_cast hj1
    refine ⟨by omega, by omega, by omega, by omega, by omega,
      Or.inr (Or.inr (Or.inl ⟨by omega, (j : ℤ), hj1', ?_⟩))⟩
    rcases h4 with ⟨h5, h6⟩ | h5
    · exact Or.inl ⟨h5, by omega⟩
    · exact Or.inr ⟨h5, by omega⟩
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hc
    have hf := tail_facts t ht
    obtain ⟨x, y, z⟩ := t
    simp only [sh, Prod.fst_add, Prod.snd_add, add_zero, Nat.cast_zero, mul_zero] at hf ⊢
    obtain ⟨h1, h2, h3⟩ := hf
    have hK : (0 : ℤ) ≤ K := by positivity
    exact ⟨by omega, by omega, by omega, by omega, by omega,
      Or.inr (Or.inr (Or.inr ⟨by omega, by omega, by omega⟩))⟩

end CD

section Chain

open Tile.Construction.Prefix.Q6serGen

open Tile.Construction.Chain.Chain

open Tile.Construction.Probe.ScheduleIdx

/-- A chain-schedule key is a column-shifted template cell of a route part. -/
theorem chain_entry (C M : ℕ) (e : IdxEntry) (he : e ∈ chainIdx C M) :
    ∃ part ∈ ((.P, (C : ℤ) + 2) :: (.F, (C : ℤ) + 1) ::
        (mtail C ++ (qtail 2 C ++ wtail C M)) : List (CKind × ℤ)),
      ∃ t ∈ chainTmpl part.1, e.1 = (32 * part.2 + t.1, t.2.1, t.2.2.1) := by
  obtain ⟨part, hp, hpe⟩ := (Tile.Construction.Chain.ProbeTailScheduleEntryPieces.mem_chainRouteIdx
      _ e).mp he
  unfold chainPieceIdx at hpe
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hpe
  refine ⟨part, hp, t, ht, ?_⟩
  simp [addKey, col, Entry.cell]

end Chain

section Sched

open Tile.Construction.Prefix.Q6serGen

open Tile.Construction.Chain.Chain

open Tile.Construction.Probe.Reset

open Tile.Construction.Probe.ScheduleIdx

open Tile.Construction.Probe.Word (val rowWord probeWord)

open Tile.Construction.Probe.RowFrame (rowParity probeTail)

/-- A complete-chronology key is a CHAIN key or has `z ≤ -3` (PROBE rows `z ≤ -7`,
reset rows `z ≤ -3`). -/
theorem complete_cases (C M : ℕ) (ds : List Bool) (e : IdxEntry)
    (he : e ∈ completeScheduleIdx C M ds) : e ∈ chainIdx C M ∨ e.1.2.2 ≤ -3 := by
  rcases (Tile.Construction.Chain.ProbeTailScheduleEntryPieces.mem_complete C M ds e).mp he with
      hChain | ⟨row, hrow, hProbe⟩ | ⟨row, hrow, hReset⟩
  · exact Or.inl hChain
  · have hb := probePassIdx_bound (rowParity row) (rowOffsetKey C M ds row)
      pInitial (probeWord (rowWord ds row)) e hProbe
    simp only [rowOffsetKey] at hb
    right; omega
  · simp only [Tile.Construction.Chain.ProbeTailScheduleEntryPieces.resetAbs, shiftEntries,
      List.mem_map] at hReset
    obtain ⟨u, hu, rfl⟩ := hReset
    have hb := Tile.Construction.Intake.OutHeight.reset_z_le (rowParity row)
        (probeTail ds row).length u hu
    simp only [addKey, rowOffsetKey]
    right; omega

end Sched

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

section Roles

open Tile.Construction.Prefix.Q6serGen (QState qdelta qInitial qgeom qgeoOf sourceState)

end Roles

end

end Tile.Construction.Intake.OwnIntakeCd



end

-- source: Tile.Construction.Passes.Out.OutgoingLegs
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Out.OutgoingLegs

open Tile.ATAM Tile.Geometry

open Tile.Construction.Chain.Footprint (ChainLeg Kind chain0 chain1 chain3 chainLegs dlyLast yF Rz T1 T31 T32 T33)

open Tile.Construction.Chain.RetentionHome (Leg Lz hz Site)

open Tile.Construction.Passes.Out.OutgoingFrames (legFrame legFrame_seam turnPoint ptOf)

open Tile.Construction.Travel.Word (stageVal chainVals slot)

open Tile.Construction.Travel.RouteOK (prog PK)

theorem chainOf_length (n : ℕ) (bay : Fin 3) : (chainOf n bay).length = len bay := by
  fin_cases bay <;> rfl

theorem chainLegAt_mem (n : ℕ) (bay : Fin 3) {idx : ℕ} (h : idx < len bay) :
    chainLegAt n bay idx ∈ chainLegs n := by
  have h' : idx < (chainOf n bay).length := by rw [chainOf_length]; exact h
  have hm : chainLegAt n bay idx ∈ chainOf n bay := by
    unfold chainLegAt; rw [List.getD_eq_getElem _ _ h']; exact List.getElem_mem h'
  fin_cases bay <;> simp only [chainLegs, List.mem_append] <;> simp only [chainOf] at hm <;> tauto

theorem legAt_lo (n : ℕ) (bay : Fin 3) {idx : ℕ} (h : idx < len bay) : (legAt n bay idx).lo =
    0 := by
  ((
      (fin_cases bay <;> simp only [len, segs, List.length_cons, List.length_nil]
                                    at h <;>
          interval_cases idx <;>
          simp only [segAt, legAt, chainLegAt, chainOf, segs, chain0, chain1, chain3, List.getD_cons_succ,
            List.getD_cons_zero, reduceCtorEq, Seg.trv.injEq, Seg.dly.injEq, Seg.tdm.injEq] at *)))

theorem kind_std (n : ℕ) (bay : Fin 3) {idx : ℕ} (h : idx < len bay)
    (hd : ∀ j, segAt bay idx ≠ .dly j) :
    (chainLegAt n bay idx).kind = .std := by
  ((
      (fin_cases bay <;> simp only [len, segs, List.length_cons, List.length_nil]
                                    at h <;>
          interval_cases idx <;>
          simp only [segAt, legAt, chainLegAt, chainOf, segs, chain0, chain1, chain3, List.getD_cons_succ,
            List.getD_cons_zero, reduceCtorEq, Seg.trv.injEq, Seg.dly.injEq, Seg.tdm.injEq] at *))) <;> first | rfl | exact absurd rfl (hd _)

theorem out_leg (n : ℕ) (bay : Fin 3) {idx : ℕ} (h : idx < len bay) (hs : segAt bay idx = .out) :
    idx = 0 ∧ (legAt n bay idx).hi = 0 ∧ (legAt n bay idx).dz = 0 := by
  ((
      (fin_cases bay <;> simp only [len, segs, List.length_cons, List.length_nil]
                                    at h <;>
          interval_cases idx <;>
          simp only [segAt, legAt, chainLegAt, chainOf, segs, chain0, chain1, chain3, List.getD_cons_succ,
            List.getD_cons_zero, reduceCtorEq, Seg.trv.injEq, Seg.dly.injEq, Seg.tdm.injEq] at *))) <;> simp_all

theorem lift_leg (n : ℕ) (bay : Fin 3) {idx : ℕ} (h : idx < len bay) (hs : segAt bay idx = .lift) :
    idx = 1 ∧ (legAt n bay idx).hi = 2 ∧ (legAt n bay idx).dz = 7 := by
  ((
      (fin_cases bay <;> simp only [len, segs, List.length_cons, List.length_nil]
                                    at h <;>
          interval_cases idx <;>
          simp only [segAt, legAt, chainLegAt, chainOf, segs, chain0, chain1, chain3, List.getD_cons_succ,
            List.getD_cons_zero, reduceCtorEq, Seg.trv.injEq, Seg.dly.injEq, Seg.tdm.injEq] at *))) <;> simp_all

theorem dly_leg (n : ℕ) (bay : Fin 3) {idx : ℕ} (h : idx < len bay) {j : ℕ}
    (hs : segAt bay idx = .dly j) :
    (legAt n bay idx).hi = dlyLast n ∧ (legAt n bay idx).dz = 0 ∧
      legAt n bay idx ∈ Tile.Construction.Passes.Delay.Cube.delayLegs n := by
  ((
      (fin_cases bay <;> simp only [len, segs, List.length_cons, List.length_nil]
                                    at h <;>
          interval_cases idx <;>
          simp only [segAt, legAt, chainLegAt, chainOf, segs, chain0, chain1, chain3, List.getD_cons_succ,
            List.getD_cons_zero, reduceCtorEq, Seg.trv.injEq, Seg.dly.injEq, Seg.tdm.injEq] at *))) <;> simp_all [Tile.Construction.Passes.Delay.Cube.delayLegs]

theorem tdm_leg (n : ℕ) (bay : Fin 3) {idx : ℕ} (h : idx < len bay) {j : ℕ}
    (hs : segAt bay idx = .tdm j) :
    (legAt n bay idx).hi = 2 ∧ (legAt n bay idx).dz = -7 := by
  ((
      (fin_cases bay <;> simp only [len, segs, List.length_cons, List.length_nil]
                                    at h <;>
          interval_cases idx <;>
          simp only [segAt, legAt, chainLegAt, chainOf, segs, chain0, chain1, chain3, List.getD_cons_succ,
            List.getD_cons_zero, reduceCtorEq, Seg.trv.injEq, Seg.dly.injEq, Seg.tdm.injEq] at *))) <;> simp_all

theorem tdn_leg (n : ℕ) (bay : Fin 3) {idx : ℕ} (h : idx < len bay) (hs : segAt bay idx = .tdn) :
    idx + 1 = len bay ∧ (legAt n bay idx).hi = 11 - (tdnOff bay : ℤ) ∧ (legAt n bay idx).dz =
        -7 := by
  ((
      (fin_cases bay <;> simp only [len, segs, List.length_cons, List.length_nil]
                                    at h <;>
          interval_cases idx <;>
          simp only [segAt, legAt, chainLegAt, chainOf, segs, chain0, chain1, chain3, List.getD_cons_succ,
            List.getD_cons_zero, reduceCtorEq, Seg.trv.injEq, Seg.dly.injEq, Seg.tdm.injEq] at *))) <;> simp_all [tdnOff, len, segs]

local notation "chainK" => Tile.Construction.Passes.Fan.StructuralWord.chainId

/-- TRAVEL legs: pass range `[0, V_j]` (`V_j = stageVal n k j`), no `z` step. -/
theorem trv_leg (n : ℕ) (bay : Fin 3) {idx : ℕ} (h : idx < len bay) {j : ℕ}
    (hs : segAt bay idx = .trv j) :
    j < (chainVals n (chainK bay)).length ∧
      (legAt n bay idx).hi = (stageVal n (chainK bay) j : ℤ) ∧ (legAt n bay idx).dz = 0 := by
  have hR := Tile.Construction.Model.Scale.passRows_add_le_height n
      (Tile.Construction.Model.Scale.widths n).1 (Tile.Construction.Model.Scale.widths n).2
  ((
      (fin_cases bay <;> simp only [len, segs, List.length_cons, List.length_nil]
                                    at h <;>
          interval_cases idx)))
  all_goals first
    | (exfalso; simp [segAt, segs] at hs; done)
    | (simp only [segAt, segs, List.getD_cons_succ, List.getD_cons_zero, Seg.trv.injEq] at hs
       subst hs
       refine ⟨?_, ?_, rfl⟩
       · simp [chainVals, Tile.Construction.Model.Scale.counters,
           Tile.Construction.Passes.Fan.StructuralWord.chainId]
       · rw [Tile.Construction.Travel.Word.stageVal_eq_chain n _ _
           (by simp [chainVals, Tile.Construction.Model.Scale.counters,
               Tile.Construction.Passes.Fan.StructuralWord.chainId])]
         simp [legAt, chainLegAt, chainOf, chain0, chain1, chain3, chainVals,
             Tile.Construction.Model.Scale.counters,
           Tile.Construction.Passes.Fan.StructuralWord.chainId, Rz, hz,
               Tile.Construction.Model.Scale.heightR5]
         all_goals omega)

/-- **Seam**: a non-DELAY leg's pass `hi + 1` (the source handoff shift `(0, 17, dz)` of its
last pass) is the next leg's pass `0`. -/
theorem seam (n : ℕ) (bay : Fin 3) {idx : ℕ} (h : idx + 1 < len bay)
    (hd : ∀ j, segAt bay idx ≠ .dly j) (b : Position 3) (s : ℕ) :
    (legFrame n b s (legAt n bay idx) (legAt n bay idx).hi).shift
        (Tile.Checker.TreeStock.pos 0 17 (legAt n bay idx).dz) =
      legFrame n b s (legAt n bay (idx + 1)) 0 := by
  have h' : idx ≤ len bay - 2 := by omega
  ((
      (fin_cases bay <;> simp only [len, segs, List.length_cons, List.length_nil]
                                    at h' <;>
          interval_cases idx)))
  all_goals first
    | exact absurd rfl (hd _)
    | (apply legFrame_seam <;>
        simp [legAt, chainLegAt, chainOf, chain0, chain1, chain3, Tile.Checker.TreeStock.pos,
          yF, Rz, hz] <;> ring)

/-- **DELAY turn**: a DELAY leg turns into the next leg
(`Tile.Construction.Passes.Out.OutgoingFrames.delay_turn`'s two premises). -/
theorem dly_turn (n : ℕ) (bay : Fin 3) {idx : ℕ} (h : idx < len bay) {j : ℕ}
    (hs : segAt bay idx = .dly j) :
    idx + 1 < len bay ∧ (legAt n bay (idx + 1)).j = (legAt n bay idx).j + 1 ∧
      (legAt n bay idx).place 0 (ptOf (turnPoint n)) = (legAt n bay (idx + 1)).place 0
          (0, 0, 0) := by
  ((
      (fin_cases bay <;> simp only [len, segs, List.length_cons, List.length_nil]
                                    at h <;>
          interval_cases idx)))
  all_goals first
    | (exfalso; simp [segAt, segs] at hs; done)
    | (refine ⟨by simp [len, segs], by simp only [legAt, chainLegAt, chainOf, chain1, chain3,
          List.getD_cons_succ, List.getD_cons_zero], ?_⟩
       simp only [legAt, chainLegAt, chainOf, chain1, chain3, List.getD_cons_succ,
          List.getD_cons_zero]
       refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
         simp [Leg.place, ptOf, turnPoint, Tile.Checker.TreeStock.pos,
             Tile.Construction.Model.Scale.rot, Tile.Construction.Model.Scale.rot1,
           Tile.Construction.Model.Scale.px, T1, T31, T32, T33] <;> ring)

theorem seg_one (bay : Fin 3) : segAt bay 1 = .lift := by fin_cases bay <;> rfl

theorem seg_two (bay : Fin 3) : segAt bay 2 = .trv 0 := by fin_cases bay <;> rfl

/-- After DELAY `j` comes TRAVEL stage `j`. -/
theorem next_dly (bay : Fin 3) {idx : ℕ} (h : idx < len bay) {j : ℕ} (hs : segAt bay idx = .dly j) :
    idx + 1 < len bay ∧ segAt bay (idx + 1) = .trv j := by
  ((
      (fin_cases bay <;> simp only [len, segs, List.length_cons, List.length_nil]
                                    at h <;>
          interval_cases idx)))
  all_goals first
    | (exfalso; simp [segAt, segs] at hs; done)
    | (simp only [segAt, segs, List.getD_cons_succ, List.getD_cons_zero, Seg.dly.injEq] at hs;
       subst hs; exact ⟨by simp [len, segs], rfl⟩)

/-- After TDM `j` comes DELAY `j`. -/
theorem next_tdm (bay : Fin 3) {idx : ℕ} (h : idx < len bay) {j : ℕ} (hs : segAt bay idx = .tdm j) :
    idx + 1 < len bay ∧ segAt bay (idx + 1) = .dly j := by
  ((
      (fin_cases bay <;> simp only [len, segs, List.length_cons, List.length_nil]
                                    at h <;>
          interval_cases idx)))
  all_goals first
    | (exfalso; simp [segAt, segs] at hs; done)
    | (simp only [segAt, segs, List.getD_cons_succ, List.getD_cons_zero, Seg.tdm.injEq] at hs;
       subst hs; exact ⟨by simp [len, segs], rfl⟩)

/-- After TRAVEL stage `j`: the program key of slot `slot k j + 1` names the next leg (a
non-final stage) or the stage is the chain's last and TDN follows. -/
theorem next_trv (n : ℕ) (bay : Fin 3) {idx : ℕ} (h : idx < len bay) {j : ℕ}
    (hs : segAt bay idx = .trv j) :
    idx + 1 < len bay ∧
      ((j + 1 < (chainVals n (chainK bay)).length ∧
          ((prog (slot (chainK bay) j + 1) = some .n ∧ segAt bay (idx + 1) = .trv (j + 1)) ∨
           (prog (slot (chainK bay) j + 1) = some .dly ∧ segAt bay (idx + 1) = .dly (j + 1)) ∨
           (prog (slot (chainK bay) j + 1) = some .tdm ∧ segAt bay (idx + 1) = .tdm (j + 1)))) ∨
       (j + 1 = (chainVals n (chainK bay)).length ∧ segAt bay (idx + 1) = .tdn ∧
          ∃ pk, prog (slot (chainK bay) j + 1) = some pk ∧ pk.isTdn = true ∧
            ∃ hoff : tdnOff bay < 12,
              Tile.Construction.Travel.TrvKey.receiver (Tile.Construction.Travel.RouteOK.exitKey pk
                  false) =
                .tdn ⟨tdnOff bay, hoff⟩)) := by
  ((
      (fin_cases bay <;> simp only [len, segs, List.length_cons, List.length_nil]
                                    at h <;>
          interval_cases idx)))
  all_goals first
    | (exfalso; simp [segAt, segs] at hs; done)
    | (simp only [segAt, segs, List.getD_cons_succ, List.getD_cons_zero, Seg.trv.injEq] at hs;
       subst hs
       refine ⟨by simp [len, segs], ?_⟩
       first
         | (left; refine ⟨by simp [chainVals, Tile.Construction.Model.Scale.counters,
              Tile.Construction.Passes.Fan.StructuralWord.chainId], ?_⟩
            first
              | (left; exact ⟨rfl, rfl⟩)
              | (right; left; exact ⟨rfl, rfl⟩)
              | (right; right; exact ⟨rfl, rfl⟩))
         | (right; exact ⟨by simp [chainVals, Tile.Construction.Model.Scale.counters,
              Tile.Construction.Passes.Fan.StructuralWord.chainId], rfl, _, rfl, rfl, by
                  decide, rfl⟩))

theorem chainLegAt_mem_chainOf (n : ℕ) (bay : Fin 3) {idx : ℕ} (h : idx < len bay) :
    chainLegAt n bay idx ∈ chainOf n bay := by
  have h' : idx < (chainOf n bay).length := by rw [chainOf_length]; exact h
  unfold chainLegAt; rw [List.getD_eq_getElem _ _ h']; exact List.getElem_mem h'

end Tile.Construction.Passes.Out.OutgoingLegs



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

theorem phiBase_succ (n : ℕ) (bay : Fin 3) {idx : ℕ} (h : idx < len bay) :
    phiBase n bay (idx + 1) = phiBase n bay idx + segFlips n bay (segAt bay idx) := by
  unfold phiBase segAt
  rw [List.take_add_one, List.map_append, List.sum_append, List.getElem?_eq_getElem h]
  simp [List.getElem?_eq_getElem h]

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

theorem canonical_cb {ρ : Root} (hc : Tile.Construction.Dispatch.Anchor.CanonicalRoot code hcode
    ρ) :
    ρ.content.cb = Tile.Construction.Seed.MacroSeedWord.seedCB code.tiles.length := by
  obtain ⟨dig, h⟩ := hc; exact h.2.2.1

theorem framed_cK (ρ : Root) (bay : Fin 3) : Framed (cK ρ bay) := ρ.framed

theorem cK_cb (ρ : Root) (bay : Fin 3) : (cK ρ bay).cb = ρ.content.cb := rfl

theorem digVal_cK (ρ : Root) (bay : Fin 3) : digVal (cK ρ bay).dig = chainId bay :=
  Tile.Construction.Passes.Fan.StructuralWord.digVal_chainDigits bay

theorem chainId_cases (bay : Fin 3) : chainId bay = 0 ∨ chainId bay = 1 ∨ chainId bay = 3 := by
  fin_cases bay <;> simp [chainId]

theorem copy_bitRun (j : Tile.Construction.Passes.Lift.CopyFamily.Pass) :
    ∀ (st : (Engine.copy j).State) (w : List Bool),
      (Tile.Construction.Passes.Out.OutgoingSource.bitRun (Engine.copy j).delta st w).1 = w
  | _, [] => rfl
  | st, b :: w => by
    simp only [Tile.Construction.Passes.Out.OutgoingSource.bitRun]
    rw [copy_bitRun j _ w]
    rfl

theorem copy_output (j : Tile.Construction.Passes.Lift.CopyFamily.Pass) (w : List Bool) :
    Engine.output (.copy j) w = w :=
  copy_bitRun j _ w

theorem tdn_bitRun (j : Tile.Construction.Passes.Tdn.Core.Pass) :
    ∀ (st : (Engine.tdn j).State) (w : List Bool),
      (Tile.Construction.Passes.Out.OutgoingSource.bitRun (Engine.tdn j).delta st w).1 = w
  | _, [] => rfl
  | st, b :: w => by
    simp only [Tile.Construction.Passes.Out.OutgoingSource.bitRun]
    rw [tdn_bitRun j _ w]
    rfl

theorem tdn_output (j : Tile.Construction.Passes.Tdn.Core.Pass) (w : List Bool) :
    Engine.output (.tdn j) w = w :=
  tdn_bitRun j _ w

/-- The next pass of a leg with step `d`. -/
theorem advance (n : ℕ) (b : Position 3) (s : ℕ) {ℓ : Tile.Construction.Chain.RetentionHome.Leg}
    {d : ℤ} (hd : ℓ.dz = d)
    (i : ℕ) :
    (legFrame n b s ℓ (i : ℤ)).shift (Tile.Checker.TreeStock.pos 0 17 d) =
      legFrame n b s ℓ ((i + 1 : ℕ) : ℤ) := by
  have h := Tile.Construction.Passes.Out.OutgoingFrames.legFrame_advance n b s ℓ i 1
  rw [hd, mul_one, mul_one] at h
  rw [h]; push_cast; rfl

/-- The last pass of a non-DELAY leg hands to pass `0` of the next leg. -/
theorem seam' (n : ℕ) (ρ : Root) (bay : Fin 3) (s : ℕ) {idx : ℕ} (h : idx + 1 < len bay)
    (hd : ∀ j, segAt bay idx ≠ .dly j) {i : ℕ} (hi : (legAt n bay idx).hi = (i : ℤ)) {d : ℤ}
    (hdz : (legAt n bay idx).dz = d) :
    (fr n ρ bay s idx i).shift (Tile.Checker.TreeStock.pos 0 17 d) = fr n ρ bay s (idx + 1) 0 := by
  have := Tile.Construction.Passes.Out.OutgoingLegs.seam n bay h hd
      (Tile.Construction.Encoding.GridLayout.slice.embed ρ.word.sender) s
  rw [hi, hdz] at this
  unfold fr; rw [this]; rfl

theorem fr_succ (n : ℕ) (ρ : Root) (bay : Fin 3) (s idx i : ℕ) {d : ℤ}
    (hdz : (legAt n bay idx).dz = d) :
    (fr n ρ bay s idx i).shift (Tile.Checker.TreeStock.pos 0 17 d) = fr n ρ bay s idx (i + 1) :=
  advance n _ s hdz i

/-- A generation-`0` DELAY run sits at its entry frame. -/
theorem run_frame_zero (run : DelayRun) (h : run.generation = 0) : run.frame = run.entryFrame := by
  unfold DelayRun.frame
  rw [h]
  refine Tile.Construction.Passes.Out.OutgoingFrames.frame_ext ?_ rfl
  show run.entryFrame.place _ = run.entryFrame.origin
  rw [show Tile.Checker.TreeStock.pos 0 (17 * ((0 : ℕ) : ℤ)) 0 = 0 by
    funext k; fin_cases k <;> simp [Tile.Checker.TreeStock.pos]]
  exact Tile.Construction.Passes.Out.OutgoingFrames.place_zero _

theorem bit_flip {r x : Bool} {m : ℕ} (h : r = xor x (oddB m)) : (!r) = xor x (oddB (m + 1)) := by
  rw [Tile.Construction.Passes.Out.OutgoingParity.oddB_succ, h]; cases x <;> cases oddB m <;> rfl

theorem toBool_flip' (p : Tile.Construction.Passes.Delay.Control.Parity) : p.flip.toBool =
    !p.toBool := by
  cases p <;> rfl

theorem word_write_bits (w : WordVersion) (b : List Bool) : (w.write b).bits = b := rfl

theorem render_len (c : Content) (mk mk' : Marks) :
    (true :: bits (render c mk)).length = (true :: bits (render c mk')).length := by
  simp only [List.length_cons, Tile.Construction.Dispatch.Cube.len_render c mk mk']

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

theorem phi_one (n : ℕ) (bay : Fin 3) (i : ℕ) : phi n bay 1 i = 1 + i := by
  simp only [phi, Tile.Construction.Passes.Out.OutgoingLegs.seg_one, passFlips]
  congr 1
  fin_cases bay <;> rfl

theorem phi_two (n : ℕ) (bay : Fin 3) (i : ℕ) : phi n bay 2 i = 4 + i := by
  simp only [phi, Tile.Construction.Passes.Out.OutgoingLegs.seg_two, passFlips]
  congr 1
  fin_cases bay <;> rfl

section Handoff

variable {n : ℕ} {ρ : Root} {bay : Fin 3} {s idx i : ℕ} {frame frame' : NativeFrame}
  {ctx' : RunContext}

theorem not_dly_out {bay : Fin 3} {idx : ℕ} (h : segAt bay idx = .out) : ∀ j,
    segAt bay idx ≠ .dly j := by
  intro j; rw [h]; exact fun h => by cases h

theorem not_dly_lift {bay : Fin 3} {idx : ℕ} (h : segAt bay idx = .lift) : ∀ j,
    segAt bay idx ≠ .dly j := by
  intro j; rw [h]; exact fun h => by cases h

theorem not_dly_trv {bay : Fin 3} {idx j' : ℕ} (h : segAt bay idx = .trv j') : ∀ j,
    segAt bay idx ≠ .dly j := by
  intro j; rw [h]; exact fun h => by cases h

theorem not_dly_tdm {bay : Fin 3} {idx j' : ℕ} (h : segAt bay idx = .tdm j') : ∀ j,
    segAt bay idx ≠ .dly j := by
  intro j; rw [h]; exact fun h => by cases h

/-- **OUT → LIFT₁** (`bterm`), with W2. -/
theorem handoff_out {piece : SourcePiece} (hA : At n ρ bay s idx i piece.context frame)
    (hseg : segAt bay idx = .out) (h : piece.handoff frame = some (.outgoing ctx' frame')) :
    At n ρ bay s 1 0 ctx' frame' := by
  obtain ⟨hidx, hsend, hlen, hbit, hcl⟩ := hA
  rw [hseg] at hcl
  obtain ⟨rfl, hfr, hkind, hbits⟩ := hcl
  obtain ⟨rfl, hhi, hdz⟩ := Tile.Construction.Passes.Out.OutgoingLegs.out_leg n bay hidx hseg
  cases piece
  case bterm word side odd exit =>
    simp only [SourcePiece.context, RunKind.out.injEq] at hkind hsend hlen hbits hbit
    obtain ⟨rfl, rfl⟩ := hkind
    simp only [SourcePiece.handoff, Option.some.injEq, HandoffTarget.outgoing.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have hout := Tile.Construction.Passes.Out.Word.bterm_output (side := ρ.side)
        (odd := !ρ.fanParity) word (cK ρ bay)
      (stage ρ.live ρ.chosen.val ρ.content.n (ρ.content.n + 1)) (ρ.chosen.val + 1) hbits
      (framed_cK ρ bay) (Tile.Construction.Transport.BayWord.stage_fan_sstar _ _ _ ρ.chosen.isLt)
      (Tile.Construction.Transport.BayWord.stage_fan_bdag _ _ _ ρ.chosen.isLt) (Nat.succ_pos _)
          ρ.chosen.isLt exit
    refine ⟨by have := Tile.Construction.Passes.Out.OutgoingLegs.len_ge bay; omega, hsend, ?_, ?_,
        ?_⟩
    · rw [word_write_bits, hout, ← hlen, hbits]; exact render_len _ _ _
    · rw [phi_one]
      simp only [runBit, Tile.Construction.Passes.Out.OutgoingParity.toBool_ofBool]
      cases ρ.fanParity <;> rfl
    · rw [Tile.Construction.Passes.Out.OutgoingLegs.seg_one]
      refine ⟨?_, Or.inl ⟨rfl, ⟨_, rfl⟩, ?_⟩⟩
      · rw [hfr]
        exact seam' n ρ bay s (by have := Tile.Construction.Passes.Out.OutgoingLegs.len_ge
                                    bay; omega)
          (not_dly_out hseg) hhi hdz
      · rw [word_write_bits, hout]; rfl
  all_goals first
    | (simp [SourcePiece.context] at hkind; done)
    | (simp [SourcePiece.handoff] at h; done)

theorem dig3 (ρ : Root) (bay : Fin 3) :
    digVal (cK ρ bay).dig = 0 ∨ digVal (cK ρ bay).dig = 1 ∨ digVal (cK ρ bay).dig = 3 := by
  rw [digVal_cK]; exact chainId_cases bay

theorem stageVal_pos' (n : ℕ) (bay : Fin 3) {j : ℕ} (hj : j < (chainVals n (chainId bay)).length) :
    modeAt (stageVal n (chainId bay) j) 0 = .D := by
  simp [modeAt, Tile.Construction.Travel.Word.stageVal_pos n _ j hj]

/-- **LIFT₁ → LIFT₂ → LIFT₃ → TRAVEL**, with W3 and FirstModeD. -/
theorem handoff_lift (W3o : Lift1Output) (W3k : Lift1Key)
    (hcb : ρ.content.cb = Tile.Construction.Seed.MacroSeedWord.seedCB n) {piece : SourcePiece}
    (hA : At n ρ bay s idx i piece.context frame)
    (hseg : segAt bay idx = .lift) (h : piece.handoff frame = some (.outgoing ctx' frame')) :
    ∃ idx' i', At n ρ bay s idx' i' ctx' frame' := by
  obtain ⟨hidx, hsend, hlen, hbit, hcl⟩ := hA
  rw [hseg] at hcl
  obtain ⟨hfr, hcases⟩ := hcl
  obtain ⟨rfl, hhi, hdz⟩ := Tile.Construction.Passes.Out.OutgoingLegs.lift_leg n bay hidx hseg
  rw [phi_one] at hbit
  rcases hcases with ⟨rfl, ⟨p, hkind⟩, hbits⟩ | ⟨rfl, ⟨p, hkind⟩, hbits⟩ | ⟨rfl, ⟨p, hkind⟩, hbits⟩
  · cases piece
    case lift1 word p' key live =>
      simp only [SourcePiece.context, RunKind.lift1.injEq] at hkind hsend hlen hbits hbit
      subst hkind
      simp only [SourcePiece.handoff, Option.some.injEq, HandoffTarget.outgoing.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have ho := W3o (cK ρ bay) (mk0 ρ bay) (framed_cK ρ bay) rfl (dig3 ρ bay)
      have hk := W3k (cK ρ bay) (mk0 ρ bay) (framed_cK ρ bay) rfl (dig3 ρ bay)
      rw [digVal_cK] at ho hk
      rw [cK_cb, hcb, firstModeD, if_pos rfl] at hk
      have hbits' : word.bits = true :: bits (render (cK ρ bay) (mk0 ρ bay)) := hbits
      rw [hbits', hk] at live
      have hkey : key = .D := (Option.some.inj live).symm
      subst hkey
      refine ⟨1, 1, hidx, hsend, ?_, ?_, ?_⟩
      · show (Engine.output .lift1 word.bits).length = _
        rw [Tile.Construction.Passes.Delay.Generation.output_length, hlen]
      · rw [phi_one]
        show p'.flip.toBool = _
        rw [toBool_flip']
        exact bit_flip hbit
      · rw [hseg]
        refine ⟨?_, Or.inr (Or.inl ⟨rfl, ⟨_, rfl⟩, ?_⟩)⟩
        · rw [hfr]; exact fr_succ n ρ bay s 1 0 hdz
        · show Engine.output .lift1 word.bits = _
          rw [hbits', ho]; rfl
    all_goals first
      | (simp [SourcePiece.context] at hkind; done)
      | (simp [SourcePiece.handoff] at h; done)
  · cases piece
    case copy word p' pass mode =>
      simp only [SourcePiece.context, RunKind.copy.injEq] at hkind hsend hlen hbits hbit
      obtain ⟨rfl, rfl, rfl⟩ := hkind
      simp only [SourcePiece.handoff, Fin.isValue, Fin.val_zero, if_true, Option.some.injEq,
        HandoffTarget.outgoing.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨1, 2, hidx, hsend, ?_, ?_, ?_⟩
      · show (Engine.output (.copy 0) word.bits).length = _
        rw [copy_output, hlen]
      · rw [phi_one]
        show p'.flip.toBool = _
        rw [toBool_flip']
        exact bit_flip hbit
      · rw [hseg]
        refine ⟨?_, Or.inr (Or.inr ⟨rfl, ⟨_, rfl⟩, ?_⟩)⟩
        · rw [hfr]; exact fr_succ n ρ bay s 1 1 hdz
        · show Engine.output (.copy 0) word.bits = _
          rw [copy_output]; exact hbits
    all_goals first
      | (simp [SourcePiece.context] at hkind; done)
      | (simp [SourcePiece.handoff] at h; done)
  · cases piece
    case copy word p' pass mode =>
      simp only [SourcePiece.context, RunKind.copy.injEq] at hkind hsend hlen hbits hbit
      obtain ⟨rfl, rfl, rfl⟩ := hkind
      simp only [SourcePiece.handoff, Fin.isValue, Fin.val_one, one_ne_zero, if_false,
        Option.some.injEq, HandoffTarget.outgoing.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have hj : 0 < (chainVals n (chainId bay)).length := by
        rcases Tile.Construction.Travel.Word.chain_shape n (chainId bay) with h | h | h <;> omega
      refine ⟨2, 0, by have := Tile.Construction.Passes.Out.OutgoingLegs.len_ge bay; omega, hsend,
          ?_, ?_, ?_⟩
      · show (Engine.output (.copy 1) word.bits).length = _
        rw [copy_output, hlen]
      · rw [phi_two]
        show p'.flip.toBool = _
        rw [toBool_flip']
        exact bit_flip hbit
      · rw [Tile.Construction.Passes.Out.OutgoingLegs.seg_two]
        refine ⟨?_, Nat.zero_le _, ⟨p'.flip, ?_⟩, ?_⟩
        · rw [hfr]
          exact seam' n ρ bay s (by have := Tile.Construction.Passes.Out.OutgoingLegs.len_ge
                                      bay; omega)
            (not_dly_lift hseg) hhi hdz
        · rw [stageVal_pos' n bay hj]; rfl
        · show Engine.output (.copy 1) word.bits = _
          rw [copy_output, hbits]
          unfold wTrv
          rw [Tile.Construction.Travel.Word.stageWord_first _ _ _ _ (by rw [cK_cb, hcb])]
          rfl
    all_goals first
      | (simp [SourcePiece.context] at hkind; done)
      | (simp [SourcePiece.handoff] at h; done)

theorem phi_trv {n : ℕ} {bay : Fin 3} {idx j : ℕ} (hseg : segAt bay idx = .trv j) (i : ℕ) :
    phi n bay idx i = phiBase n bay idx + i := by
  simp [phi, hseg, passFlips]

theorem phi_succ_trv {n : ℕ} {bay : Fin 3} {idx j : ℕ} (hidx : idx < len bay)
    (hseg : segAt bay idx = .trv j) :
    phi n bay (idx + 1) 0 = phi n bay idx (stageVal n (chainId bay) j) + 1 := by
  rw [phi_trv hseg]
  simp only [phi, phiBase_succ n bay hidx, hseg, segFlips]
  cases segAt bay (idx + 1) <;> simp [passFlips] <;> omega

/-- The DELAY run started at generation `0` by a handoff. -/
theorem dly_entry_clause {n : ℕ} {ρ : Root} {bay : Fin 3} {s idx j : ℕ} (run : DelayRun)
    (hg : run.generation = 0) (hm : run.mode = .D) (hF : run.entryFrame = fr n ρ bay s idx 0)
    (hw : run.original.bits = wTrv n ρ bay j 0) :
    Clause n ρ bay s idx 0 ⟨run.word, .delay run⟩ run.entryFrame (.dly j) :=
  ⟨run, rfl, (run_frame_zero run hg).symm, hF, hg, hm, hw, by rw [hg]; exact Nat.zero_le _⟩

/-- **TRAVEL route handoffs** (W4): the next pass of the stage, or the next leg. -/
theorem handoff_trv (hcb : ρ.content.cb = Tile.Construction.Seed.MacroSeedWord.seedCB n)
    {piece : SourcePiece} {j : ℕ}
    (hA : At n ρ bay s idx i piece.context frame)
    (hseg : segAt bay idx = .trv j) (h : piece.handoff frame = some (.outgoing ctx' frame')) :
    ∃ idx' i', At n ρ bay s idx' i' ctx' frame' := by
  obtain ⟨hidx, hsend, hlen, hbit, hcl⟩ := hA
  rw [hseg] at hcl
  obtain ⟨hfr, hiV, ⟨p, hkind⟩, hbits⟩ := hcl
  obtain ⟨hj, hhi, hdz⟩ := Tile.Construction.Passes.Out.OutgoingLegs.trv_leg n bay hidx hseg
  have hcb' : (cK ρ bay).cb = Tile.Construction.Seed.MacroSeedWord.seedCB n := by rw [cK_cb, hcb]
  cases piece
  case travelRoute word p' mode key live =>
    simp only [SourcePiece.context, RunKind.travel.injEq] at hkind hsend hlen hbits hbit
    obtain ⟨rfl, rfl⟩ := hkind
    simp only [SourcePiece.handoff, Option.some.injEq] at h
    have hbits' : word.bits = stageWord (cK ρ bay) (mk0 ρ bay) n (chainId bay) j i := hbits
    have hout : (SourcePiece.travelRoute word p' (modeAt (stageVal n (chainId bay) j) i) key
        live).output =
        Engine.output (.travel (modeAt (stageVal n (chainId bay) j) i)) word.bits := rfl
    rw [hout] at h
    rcases Nat.lt_or_ge i (stageVal n (chainId bay) j) with hq | hq
    · -- a decrement pass
      obtain ⟨ho, hk⟩ := Tile.Construction.Travel.Word.travel_step (cK ρ bay) (mk0 ρ bay) n
          (chainId bay) j i hj hq
      rw [← hbits'] at ho hk
      rw [hk] at live
      simp only [Option.some.injEq, Tile.Construction.Travel.TrvControl.FinalKey.live.injEq] at live
      subst live
      rw [phi_trv hseg] at hbit
      have hlen' : (Engine.output (.travel (modeAt (stageVal n (chainId bay) j) i))
          word.bits).length =
          Tile.Construction.Model.Scale.wordLengthR5 n := by
              rw [Tile.Construction.Passes.Delay.Generation.output_length, hlen]
      split_ifs at h with hne
      · simp only [travelReceiver, Tile.Construction.Travel.TrvKey.receiver,
          HandoffTarget.outgoing.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        refine ⟨idx, i + 1, hidx, hsend, hlen', ?_, ?_⟩
        · rw [phi_trv hseg]; show p'.flip.toBool = _; rw [toBool_flip']; exact bit_flip hbit
        · rw [hseg]
          refine ⟨by rw [hfr]; exact fr_succ n ρ bay s idx i hdz, by omega, ⟨p'.flip, ?_⟩, ho⟩
          simp only [modeAt, RunKind.travel.injEq, true_and]
          rw [if_pos (by omega)]
      · simp only [travelReceiver, Tile.Construction.Travel.TrvKey.receiver,
          HandoffTarget.outgoing.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        refine ⟨idx, i + 1, hidx, hsend, hlen', ?_, ?_⟩
        · rw [phi_trv hseg]; show p'.flip.toBool = _; rw [toBool_flip']; exact bit_flip hbit
        · rw [hseg]
          refine ⟨by rw [hfr]; exact fr_succ n ρ bay s idx i hdz, by omega, ⟨p'.flip, ?_⟩, ho⟩
          simp only [modeAt, RunKind.travel.injEq, true_and]
          rw [if_neg (by omega)]
    · -- the exit pass
      obtain rfl : i = stageVal n (chainId bay) j := le_antisymm hiV hq
      have hlen' : (Engine.output (.travel (modeAt (stageVal n (chainId bay) j)
          (stageVal n (chainId bay) j))) word.bits).length =
              Tile.Construction.Model.Scale.wordLengthR5 n := by
        rw [Tile.Construction.Passes.Delay.Generation.output_length, hlen]
      have hflip : ∀ x : Bool, x = p'.flip.toBool →
          x = xor (!ρ.fanParity) (oddB (phi n bay (idx + 1) 0)) := by
        intro x hx; rw [hx, toBool_flip', phi_succ_trv hidx hseg]; exact bit_flip hbit
      obtain ⟨hidx1, hnext⟩ := Tile.Construction.Passes.Out.OutgoingLegs.next_trv n bay hidx hseg
      have hfr' : frame.shift (Tile.Checker.TreeStock.pos 0 17 0) = fr n ρ bay s (idx + 1) 0 := by
        rw [hfr]; exact seam' n ρ bay s hidx1 (not_dly_trv hseg) hhi hdz
      rcases hnext with ⟨hj1, hpk⟩ | ⟨hjl, hsegn, pk, hpk, htdn, hoff, hrec⟩
      · rcases hpk with ⟨hpk, hsegn⟩ | ⟨hpk, hsegn⟩ | ⟨hpk, hsegn⟩
        · obtain ⟨ho, hk⟩ := Tile.Construction.Travel.Word.travel_exit (cK ρ bay) (mk0 ρ bay) n
            (chainId bay) j
            hj1 _ hpk rfl
          rw [← hbits'] at ho hk
          rw [hk] at live
          simp only [Option.some.injEq, Tile.Construction.Travel.TrvControl.FinalKey.live.injEq]
              at live
          subst live
          simp only [travelReceiver, Tile.Construction.Travel.RouteOK.exitKey, if_true,
              Tile.Construction.Travel.TrvKey.receiver,
            HandoffTarget.outgoing.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          refine ⟨idx + 1, 0, hidx1, hsend, hlen', hflip _ rfl, ?_⟩
          rw [hsegn]
          refine ⟨hfr', Nat.zero_le _, ⟨p'.flip, ?_⟩, ho⟩
          rw [stageVal_pos' n bay hj1]
        · obtain ⟨ho, hk⟩ := Tile.Construction.Travel.Word.travel_exit (cK ρ bay) (mk0 ρ bay) n
            (chainId bay) j
            hj1 _ hpk rfl
          rw [← hbits'] at ho hk
          rw [hk] at live
          simp only [Option.some.injEq, Tile.Construction.Travel.TrvControl.FinalKey.live.injEq]
              at live
          subst live
          simp only [travelReceiver, Tile.Construction.Travel.RouteOK.exitKey, if_true,
              Tile.Construction.Travel.TrvKey.receiver,
            HandoffTarget.outgoing.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          refine ⟨idx + 1, 0, hidx1, hsend, ?_, hflip _ rfl, ?_⟩
          · show (Tile.Construction.Passes.Delay.Word.stageRow _ 0).length = _
            rw [Tile.Construction.Passes.Delay.Word.stageRow_length]; exact hlen'
          · rw [hsegn]
            exact dly_entry_clause _ rfl rfl hfr' ho
        · obtain ⟨ho, hk⟩ := Tile.Construction.Travel.Word.travel_exit (cK ρ bay) (mk0 ρ bay) n
            (chainId bay) j
            hj1 _ hpk rfl
          rw [← hbits'] at ho hk
          rw [hk] at live
          simp only [Option.some.injEq, Tile.Construction.Travel.TrvControl.FinalKey.live.injEq]
              at live
          subst live
          simp only [travelReceiver, Tile.Construction.Travel.RouteOK.exitKey, if_true,
              Tile.Construction.Travel.TrvKey.receiver,
            HandoffTarget.outgoing.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          refine ⟨idx + 1, 0, hidx1, hsend, hlen', hflip _ rfl, ?_⟩
          rw [hsegn]
          exact ⟨hfr', by norm_num, p'.flip.toBool, rfl, ho⟩
      · obtain ⟨ho, hk⟩ := Tile.Construction.Travel.Word.travel_last (cK ρ bay) (mk0 ρ bay) n
          (chainId bay) j
          hcb' hjl pk hpk htdn
        rw [← hbits'] at ho hk
        rw [hk] at live
        simp only [Option.some.injEq, Tile.Construction.Travel.TrvControl.FinalKey.live.injEq]
            at live
        subst live
        unfold travelReceiver at h
        rw [hrec] at h
        simp only [HandoffTarget.outgoing.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        refine ⟨idx + 1, 0, hidx1, hsend, hlen', hflip _ rfl, ?_⟩
        rw [hsegn]
        exact ⟨hfr', hoff, p'.flip.toBool, rfl, ho⟩
  all_goals first
    | (simp [SourcePiece.context] at hkind; done)
    | (simp [SourcePiece.handoff] at h; done)

theorem phi_dly {n : ℕ} {bay : Fin 3} {idx j : ℕ} (hseg : segAt bay idx = .dly j) (i : ℕ) :
    phi n bay idx i = phiBase n bay idx := by
  simp [phi, hseg, passFlips]

theorem phi_tdm {n : ℕ} {bay : Fin 3} {idx j : ℕ} (hseg : segAt bay idx = .tdm j) (i : ℕ) :
    phi n bay idx i = phiBase n bay idx + i := by
  simp [phi, hseg, passFlips]

theorem phi_tdn {n : ℕ} {bay : Fin 3} {idx : ℕ} (hseg : segAt bay idx = .tdn) (i : ℕ) :
    phi n bay idx i = phiBase n bay idx + i := by
  simp [phi, hseg, passFlips]

/-- **DELAY handoffs**: the next generation, or the final deposit's TRAVEL relaunch. -/
theorem handoff_dly {piece : SourcePiece} {j : ℕ}
    (hA : At n ρ bay s idx i piece.context frame)
    (hseg : segAt bay idx = .dly j) (h : piece.handoff frame = some (.outgoing ctx' frame')) :
    ∃ idx' i', At n ρ bay s idx' i' ctx' frame' := by
  obtain ⟨hidx, hsend, hlen, hbit, hcl⟩ := hA
  rw [hseg] at hcl
  obtain ⟨run, hctx, hfr, hF, hg, hm, hw, hG⟩ := hcl
  have hstop : Tile.Construction.Passes.Delay.Generation.Stoppable run.original.bits := by
    rw [hw]; exact stoppable_of_render _ _
  have holen : run.original.bits.length = Tile.Construction.Model.Scale.wordLengthR5 n := by
    have h1 := hlen; rw [hctx] at h1
    change (Tile.Construction.Passes.Delay.Word.stageRow run.original.bits run.generation).length =
        _ at h1
    rwa [Tile.Construction.Passes.Delay.Word.stageRow_length] at h1
  rw [hctx] at hsend hbit
  rw [phi_dly hseg] at hbit
  simp only [runBit] at hbit
  cases piece
  case delayIdle run' phase key =>
    have hr : run' = run := by
      simp only [SourcePiece.context, RunContext.mk.injEq, RunKind.delay.injEq] at hctx
      exact hctx.2
    subst hr
    simp only [SourcePiece.handoff, Option.some.injEq, HandoffTarget.outgoing.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have hlt := Tile.Construction.Passes.Delay.Generation.lt_of_idle run' hstop hG key
    refine ⟨idx, i + 1, hidx, hsend, ?_, ?_, ?_⟩
    · show (Tile.Construction.Passes.Delay.Word.stageRow _ _).length = _
      rw [Tile.Construction.Passes.Delay.Word.stageRow_length]; exact holen
    · rw [phi_dly hseg]; exact hbit
    · rw [hseg]
      exact ⟨run'.next, rfl, rfl, hF, by simp [DelayRun.next, hg], hm, hw, by
        simp only [DelayRun.next]; omega⟩
  case delayTail run' dep cont =>
    have hr : run' = run := by
      simp only [SourcePiece.context, RunContext.mk.injEq, RunKind.delay.injEq] at hctx
      exact hctx.2
    subst hr
    simp only [SourcePiece.handoff, Option.some.injEq, HandoffTarget.outgoing.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have hlt := Tile.Construction.Passes.Delay.Generation.lt_of_continuing run' hstop hG cont
    refine ⟨idx, i + 1, hidx, hsend, ?_, ?_, ?_⟩
    · show (Tile.Construction.Passes.Delay.Word.stageRow _ _).length = _
      rw [Tile.Construction.Passes.Delay.Word.stageRow_length]; exact holen
    · rw [phi_dly hseg]; exact hbit
    · rw [hseg]
      exact ⟨run'.next, rfl, rfl, hF, by simp [DelayRun.next, hg], hm, hw, by
        simp only [DelayRun.next]; omega⟩
  case delayNew run' dep =>
    have hr : run' = run := by
      simp only [SourcePiece.context, RunContext.mk.injEq, RunKind.delay.injEq] at hctx
      exact hctx.2
    subst hr
    simp only [SourcePiece.handoff] at h
    split at h
    next phase b f hk =>
      simp only [Option.some.injEq, HandoffTarget.outgoing.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have hl := Tile.Construction.Passes.Out.OutgoingParity.delayNew_launch run' hk hstop hG
      obtain ⟨hidx1, hsegn⟩ := Tile.Construction.Passes.Out.OutgoingLegs.next_dly bay hidx hseg
      obtain ⟨-, hturnj, hplace⟩ := Tile.Construction.Passes.Out.OutgoingLegs.dly_turn n bay hidx
          hseg
      obtain ⟨hj, -, -⟩ := Tile.Construction.Passes.Out.OutgoingLegs.trv_leg n bay hidx1 hsegn
      have hF0 : run'.entryFrame = legFrame n (Tile.Construction.Encoding.GridLayout.slice.embed
          ρ.word.sender) s
          (legAt n bay idx) 0 := by rw [hF]; unfold fr; simp
      have hturn : run'.turnedFrame = fr n ρ bay s (idx + 1) 0 := by
        rw [Tile.Construction.Passes.Out.OutgoingFrames.delay_turn n run' hF0 (by rw [holen]; rfl)
            hturnj hplace]
        unfold fr; simp
      refine ⟨idx + 1, 0, hidx1, hsend, ?_, ?_, ?_⟩
      · show run'.original.bits.length = _; exact holen
      · show (Tile.Construction.Passes.Delay.Control.uniformLaunch run'.parity phase).toBool = _
        rw [hl, hbit]
        simp only [phi, phiBase_succ n bay hidx, hseg, segFlips, hsegn, passFlips, Nat.add_zero]
      · rw [hsegn]
        refine ⟨hturn, Nat.zero_le _, ⟨Tile.Construction.Passes.Delay.Control.uniformLaunch
            run'.parity phase, ?_⟩, hw⟩
        rw [hm, stageVal_pos' n bay hj]; rfl
    next => simp at h
  all_goals first
    | (simp [SourcePiece.context] at hctx; done)
    | (simp [SourcePiece.handoff] at h; done)

/-- **TDM route handoffs**: the next TDM pass, or the DELAY entry after the third. -/
theorem handoff_tdm {piece : SourcePiece} {j : ℕ}
    (hA : At n ρ bay s idx i piece.context frame)
    (hseg : segAt bay idx = .tdm j) (h : piece.handoff frame = some (.outgoing ctx' frame')) :
    ∃ idx' i', At n ρ bay s idx' i' ctx' frame' := by
  obtain ⟨hidx, hsend, hlen, hbit, hcl⟩ := hA
  rw [hseg] at hcl
  obtain ⟨hfr, hi3, p, hkind, hbits⟩ := hcl
  obtain ⟨hhi, hdz⟩ := Tile.Construction.Passes.Out.OutgoingLegs.tdm_leg n bay hidx hseg
  rw [phi_tdm hseg] at hbit
  cases piece
  case tdmRoute word pass mode p' =>
    simp only [SourcePiece.context, RunKind.tdm.injEq] at hkind hsend hlen hbits hbit
    obtain ⟨rfl, rfl, rfl⟩ := hkind
    simp only [runBit] at hbit
    simp only [SourcePiece.handoff] at h
    split_ifs at h with hlt
    · simp only [Option.some.injEq, HandoffTarget.outgoing.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨idx, i + 1, hidx, hsend, ?_, ?_, ?_⟩
      · show (Engine.output (.tdm _) word.bits).length = _
        rw [Tile.Construction.Passes.Delay.Generation.tdm_output, hlen]
      · rw [phi_tdm hseg]; exact bit_flip hbit
      · rw [hseg]
        refine ⟨by rw [hfr]; exact fr_succ n ρ bay s idx i hdz, by simp at hlt; omega, !p', rfl, ?_⟩
        show Engine.output (.tdm _) word.bits = _
        rw [Tile.Construction.Passes.Delay.Generation.tdm_output]; exact hbits
    · simp only [Option.some.injEq, HandoffTarget.outgoing.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have hi2 : i = 2 := by simp at hlt; omega
      subst hi2
      obtain ⟨hidx1, hsegn⟩ := Tile.Construction.Passes.Out.OutgoingLegs.next_tdm bay hidx hseg
      have hfr' : frame.shift (Tile.Checker.TreeStock.pos 0 17 (-7)) =
          fr n ρ bay s (idx + 1) 0 := by
        rw [hfr]; exact seam' n ρ bay s hidx1 (not_dly_tdm hseg) (by rw [hhi]; rfl) hdz
      refine ⟨idx + 1, 0, hidx1, hsend, ?_, ?_, ?_⟩
      · show (Tile.Construction.Passes.Delay.Word.stageRow _ 0).length = _
        rw [Tile.Construction.Passes.Delay.Word.stageRow_length]
        show (Engine.output (.tdm _) word.bits).length = _
        rw [Tile.Construction.Passes.Delay.Generation.tdm_output, hlen]
      · show (Tile.Construction.Passes.Tdm.RouteFamily.delayParity (!p')).toBool = _
        simp only [phi, phiBase_succ n bay hidx, hseg, segFlips, hsegn, passFlips, Nat.add_zero]
        have hb := bit_flip hbit
        rw [show phiBase n bay idx + 3 = phiBase n bay idx + 2 + 1 by omega, ← hb]
        cases p' <;> rfl
      · rw [hsegn]
        refine dly_entry_clause _ rfl rfl hfr' ?_
        show Engine.output (.tdm _) word.bits = _
        rw [Tile.Construction.Passes.Delay.Generation.tdm_output]; exact hbits
  all_goals first
    | (simp [SourcePiece.context] at hkind; done)
    | (simp [SourcePiece.handoff] at h; done)

/-- **TDN route handoffs**: the next TDN pass (pass `11` leaves the outgoing graph). -/
theorem handoff_tdn {piece : SourcePiece}
    (hA : At n ρ bay s idx i piece.context frame)
    (hseg : segAt bay idx = .tdn) (h : piece.handoff frame = some (.outgoing ctx' frame')) :
    ∃ idx' i', At n ρ bay s idx' i' ctx' frame' := by
  obtain ⟨hidx, hsend, hlen, hbit, hcl⟩ := hA
  rw [hseg] at hcl
  obtain ⟨hfr, hoff, p, hkind, hbits⟩ := hcl
  obtain ⟨-, hhi, hdz⟩ := Tile.Construction.Passes.Out.OutgoingLegs.tdn_leg n bay hidx hseg
  rw [phi_tdn hseg] at hbit
  cases piece
  case tdnRoute word pass p' =>
    simp only [SourcePiece.context, RunKind.tdn.injEq] at hkind hsend hlen hbits hbit
    obtain ⟨rfl, rfl⟩ := hkind
    simp only [runBit] at hbit
    simp only [SourcePiece.handoff] at h
    split_ifs at h with hlt
    · simp only [Option.some.injEq, HandoffTarget.outgoing.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨idx, i + 1, hidx, hsend, ?_, ?_, ?_⟩
      · show (Engine.output (.tdn _) word.bits).length = _
        rw [tdn_output, hlen]
      · rw [phi_tdn hseg]; exact bit_flip hbit
      · rw [hseg]
        refine ⟨by rw [hfr]; exact fr_succ n ρ bay s idx i hdz,
          by first | omega | (simp at hlt; omega), !p', rfl, ?_⟩
        show Engine.output (.tdn _) word.bits = _
        rw [tdn_output]; exact hbits
    · simp at h
  all_goals first
    | (simp [SourcePiece.context] at hkind; done)
    | (simp [SourcePiece.handoff] at h; done)

end Handoff

/-- **Every outgoing handoff keeps `At`.** -/
theorem handoff_at (W3o : Lift1Output) (W3k : Lift1Key) {n : ℕ} {ρ : Root} {bay : Fin 3}
    {s idx i : ℕ} {frame frame' : NativeFrame} {ctx' : RunContext}
    (hcb : ρ.content.cb = Tile.Construction.Seed.MacroSeedWord.seedCB n) {piece : SourcePiece}
    (hA : At n ρ bay s idx i piece.context frame)
    (h : piece.handoff frame = some (.outgoing ctx' frame')) :
    ∃ idx' i', At n ρ bay s idx' i' ctx' frame' := by
  cases hseg : segAt bay idx with
  | out => exact ⟨1, 0, handoff_out hA hseg h⟩
  | lift => exact handoff_lift W3o W3k hcb hA hseg h
  | trv j => exact handoff_trv hcb hA hseg h
  | dly j => exact handoff_dly hA hseg h
  | tdm j => exact handoff_tdm hA hseg h
  | tdn => exact handoff_tdn hA hseg h

theorem two_le_L (n : ℕ) : 2 ≤ Tile.Construction.Model.Scale.wordLengthR5 n :=
    Tile.Construction.Model.PayloadScale.two_le_wordLengthR5 n

end Tile.Construction.Passes.Out.OutgoingEnvelope



end

end

-- source: Tile.Construction.Arm.Cube
section

set_option autoImplicit false

namespace Tile.Construction.Arm.Cube

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Prefix.Source Tile.Construction.Passes.Out.OutgoingEnvelope

open Tile.Construction.Passes.Out.OutgoingLegs

open Tile.Construction.Passes.Out.OutgoingSource (Occurrence RunContext SourcePiece NativeFrame)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root)

open Tile.Construction.Model.ServiceInstallLayout (destination exitSide)

open Tile.Construction.Passes.Out.OutgoingFrames (legFrame)

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-- **`pre_cube` on the arm.** Every occurrence of `O[ρ,bay]` lies in the cube of the sender block
or in the cube of the block across the chain's exit side. -/
theorem o_cube {ρ : Root} {bay : Fin 3} {x : Occurrence} (h : O_at code hcode hseed ρ bay x) :
    Tile.Construction.Progress.FiniteEnvelope.InCube code ρ.word.sender x.position ∨
      Tile.Construction.Progress.FiniteEnvelope.InCube code
        (destination (ρ.word.sender, exitSide (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex
            ρ.side) bay)) x.position := by
  obtain ⟨-, -, s, hs, idx, i, hidx, -, hlen, -, hcl⟩ := h
  have hexit : (⟨s % 4, Nat.mod_lt _ (by norm_num)⟩ : Fin 4) =
      Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex ρ.side := by
    apply Fin.ext
    show s % 4 = _
    rw [← hs, ρ.frame_eq]
  unfold Tile.Construction.Progress.FiniteEnvelope.InCube
  rw [← hexit]
  have hm : x.localMove ∈ x.source.moves x.frame.turn := List.getElem_mem _
  have hL1 : 1 ≤ x.source.context.word.bits.length := by
    rw [hlen]; have := two_le_L code.tiles.length; omega
  have hpos : x.position = x.frame.place x.localMove.1 := rfl
  have hstd : ∀ (hd : ∀ j, segAt bay idx ≠ .dly j),
      x.frame = fr code.tiles.length ρ bay s idx i → (i : ℤ) ≤
          (legAt code.tiles.length bay idx).hi →
      Blocks.blockIndex (Tile.Construction.Model.Repr.blockScale code.tiles.length) x.position =
          Tile.Construction.Encoding.GridLayout.slice.embed ρ.word.sender ∨
        Blocks.blockIndex (Tile.Construction.Model.Repr.blockScale code.tiles.length) x.position =
          Tile.Construction.Encoding.GridLayout.slice.embed
            (destination (ρ.word.sender, exitSide ⟨s % 4, Nat.mod_lt _ (by norm_num)⟩ bay)) := by
    intro hd hfr hhi
    have hk : ∀ run, x.source.context.kind ≠ .delay run := by
      intro run hrun
      have hcl' := hcl
      cases hseg : segAt bay idx with
      | dly j => exact hd j hseg
      | out => rw [hseg] at hcl'; rw [hcl'.2.2.1] at hrun; cases hrun
      | lift =>
          rw [hseg] at hcl'
          rcases hcl'.2 with ⟨-, ⟨p, hp⟩, -⟩ | ⟨-, ⟨p, hp⟩, -⟩ | ⟨-, ⟨p, hp⟩, -⟩ <;>
            rw [hp] at hrun <;> cases hrun
      | trv j => rw [hseg] at hcl'; obtain ⟨-, -, ⟨p, hp⟩, -⟩ := hcl'; rw [hp] at hrun; cases hrun
      | tdm j => rw [hseg] at hcl'; obtain ⟨-, h3, p, hp, -⟩ := hcl'; rw [hp] at hrun; cases hrun
      | tdn => rw [hseg] at hcl'; obtain ⟨-, h3, p, hp, -⟩ := hcl'; rw [hp] at hrun; cases hrun
    have hbox := std_piece_box x.source hk hL1 x.frame.turn hm
    rw [hlen] at hbox
    rw [hpos, hfr]
    unfold fr
    rw [Tile.Construction.Passes.Out.OutgoingFrames.legFrame_place]
    refine env_face code.tiles.length ρ.word.sender s bay
      (chainLegAt_mem_chainOf code.tiles.length bay hidx)
      (chainLegAt_mem code.tiles.length bay hidx)
      (kind_std code.tiles.length bay hidx hd) ?_ hhi hbox
    show (legAt code.tiles.length bay idx).lo ≤ _
    rw [legAt_lo _ bay hidx]; exact Nat.cast_nonneg _
  cases hseg : segAt bay idx with
  | out =>
      rw [hseg] at hcl
      obtain ⟨rfl, hfr, -, -⟩ := hcl
      obtain ⟨-, hhi, -⟩ := out_leg code.tiles.length bay hidx hseg
      exact hstd (not_dly_out hseg) hfr (by rw [hhi]; rfl)
  | lift =>
      rw [hseg] at hcl
      obtain ⟨hfr, hc3⟩ := hcl
      obtain ⟨-, hhi, -⟩ := lift_leg code.tiles.length bay hidx hseg
      refine hstd (not_dly_lift hseg) hfr ?_
      rw [hhi]
      rcases hc3 with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> norm_num
  | trv j =>
      rw [hseg] at hcl
      obtain ⟨hfr, hiV, -, -⟩ := hcl
      obtain ⟨-, hhi, -⟩ := trv_leg code.tiles.length bay hidx hseg
      exact hstd (not_dly_trv hseg) hfr (by rw [hhi]; exact_mod_cast hiV)
  | tdm j =>
      rw [hseg] at hcl
      obtain ⟨hfr, hi3, -⟩ := hcl
      obtain ⟨hhi, -⟩ := tdm_leg code.tiles.length bay hidx hseg
      exact hstd (not_dly_tdm hseg) hfr (by rw [hhi]; omega)
  | tdn =>
      rw [hseg] at hcl
      obtain ⟨hfr, hoff, -⟩ := hcl
      obtain ⟨-, hhi, -⟩ := tdn_leg code.tiles.length bay hidx hseg
      refine hstd (fun j h => by rw [hseg] at h; cases h) hfr ?_
      rw [hhi]; omega
  | dly j =>
      rw [hseg] at hcl
      obtain ⟨run, hctx, hfr, hF, hg, -, hw, hG⟩ := hcl
      obtain ⟨-, hdz, hmem⟩ := dly_leg code.tiles.length bay hidx hseg
      have hk : x.source.context.kind = .delay run := by rw [hctx]
      have hrl : run.word.bits.length = Tile.Construction.Model.Scale.wordLengthR5
          code.tiles.length := by
        rw [← hlen, hctx]
      have holen : run.original.bits.length = Tile.Construction.Model.Scale.wordLengthR5
          code.tiles.length := by
        rw [← hrl]; exact (Tile.Construction.Passes.Delay.Word.stageRow_length _ _).symm
      have hbox := Tile.Construction.Passes.Delay.Cube.delay_moves_box x.source run hk
        (by rw [hrl]; have := two_le_L code.tiles.length; omega) x.frame.turn hm
      rw [hrl] at hbox
      have hF0 : run.entryFrame = legFrame code.tiles.length
          (Tile.Construction.Encoding.GridLayout.slice.embed ρ.word.sender) s
              (legAt code.tiles.length bay idx) 0 := by
        rw [hF]; unfold fr; simp
      have hframe := Tile.Construction.Passes.Out.OutgoingFrames.delay_frame code.tiles.length run
          hF0 hdz
      have hGd : (run.generation : ℤ) ≤ Tile.Construction.Chain.Footprint.dlyLast
          code.tiles.length := by
        have := Tile.Construction.Chain.DelayBox.lastPass_eq_dlyLast (w := run.original.bits)
            code.tiles.length holen
        have hG' : (run.generation : ℤ) ≤
            (Tile.Construction.Passes.Delay.Generation.lastGeneration run.original.bits : ℤ) := by
          exact_mod_cast hG
        exact hG'.trans (le_of_eq this)
      left
      rw [hpos, hfr, hframe, Tile.Construction.Passes.Out.OutgoingFrames.legFrame_place]
      apply Tile.Construction.Passes.Delay.Cube.delay_leg_cube code.tiles.length _ s hmem
          (Nat.cast_nonneg _)
      · unfold Tile.Construction.Chain.Footprint.dlyLast at hGd
        have : (2 : ℤ) ≤ Tile.Construction.Chain.RetentionHome.Lz code.tiles.length := by
          unfold Tile.Construction.Chain.RetentionHome.Lz; exact_mod_cast two_le_L code.tiles.length
        omega
      · exact hbox

end Tile.Construction.Arm.Cube



end

-- source: Tile.Construction.Select.OwnClearance
section

set_option autoImplicit false

namespace Tile.Construction.Select.OwnClearance

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Intake.ReceiverCube

open Tile.Construction.Intake.OwnIntakeRet Tile.Construction.Intake.OwnIntakeCd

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

/-- The complete P5 chronology consists of CHAIN keys and negative-height cells. -/
theorem completeS_chain_or_low (n : Nat) {S : System 3 String} {s : Fin 4}
    {pl : S.Placement}
    (hmem : pl ∈ Tile.Construction.Probe.TailSchedule.completeScheduleS S s
        (Tile.Construction.Model.PayloadScale.r5C n)
      (Tile.Construction.Model.PayloadScale.r5M n) (Tile.Construction.Seed.MacroSeedWord.seedProbe
          n)) :
    (∃ e ∈ Tile.Construction.Probe.ScheduleIdx.chainIdx (Tile.Construction.Model.PayloadScale.r5C n)
        (Tile.Construction.Model.PayloadScale.r5M n),
      pl.position = Tile.Construction.Intake.LaneExtra.keyPos e.1) ∨ pl.position 2 ≤ -3 := by
  have hp := List.mem_map_of_mem (f := fun pl : S.Placement => pl.position) hmem
  rw [Tile.Construction.Probe.TailSchedule.completeScheduleS_positions _
      Tile.Construction.Native.ProbeTailLawU.refP5] at hp
  obtain ⟨pl0,hpl0,hpos⟩ := List.mem_map.mp hp
  have hcell := Tile.Construction.Intake.ProbeTailInTailNative.schedCell_of_complete_mem _ _ _ _
      hpl0
  obtain ⟨e,he,hek⟩ := List.mem_map.mp hcell
  rw [hpos] at hek
  have hkey : pl.position = Tile.Construction.Intake.LaneExtra.keyPos e.1 := by
    rw [hek]
    funext i; fin_cases i <;> rfl
  rcases complete_cases _ _ _ e he with hc | hz
  · exact Or.inl ⟨e,hc,hkey⟩
  · right
    rw [hkey]
    exact hz

end

end Tile.Construction.Select.OwnClearance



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

/-- Under `At`, a DELAY context is its run's context. -/
theorem at_delay {ctx : RunContext} (hA : At n ρ bay s idx i ctx f) (run : DelayRun)
    (hk : ctx.kind = .delay run) : ctx = ⟨run.word, .delay run⟩ := by
  obtain ⟨-, -, -, -, hcl⟩ := hA
  cases hseg : segAt bay idx with
  | dly j =>
      rw [hseg] at hcl
      obtain ⟨run', hctx, -⟩ := hcl
      subst hctx
      have : run' = run := by simpa using hk
      rw [this]
  | out => rw [hseg] at hcl; rw [hcl.2.2.1] at hk; cases hk
  | lift =>
      rw [hseg] at hcl
      rcases hcl.2 with ⟨-, ⟨p, hp⟩, -⟩ | ⟨-, ⟨p, hp⟩, -⟩ | ⟨-, ⟨p, hp⟩, -⟩ <;>
        rw [hp] at hk <;> cases hk
  | trv j => rw [hseg] at hcl; obtain ⟨-, -, ⟨p, hp⟩, -⟩ := hcl; rw [hp] at hk; cases hk
  | tdm j => rw [hseg] at hcl; obtain ⟨-, h3, p, hp, -⟩ := hcl; rw [hp] at hk; cases hk
  | tdn => rw [hseg] at hcl; obtain ⟨-, h3, p, hp, -⟩ := hcl; rw [hp] at hk; cases hk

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

/-- **Every piece of the iteration satisfies `At`.** -/
theorem armFrom_at (hcb : ρ.content.cb = Tile.Construction.Seed.MacroSeedWord.seedCB n) :
    ∀ (k : ℕ) {idx i : ℕ} {ctx : RunContext} {f : NativeFrame},
      At n ρ bay s idx i ctx f →
      ∀ x ∈ armFrom k ctx f, ∃ idx' i', At n ρ bay s idx' i' x.1.context x.2
  | 0, _, _, _, _, _ => by intro x hx; simp [armFrom] at hx
  | k + 1, idx, i, ctx, f, hA => by
      intro x hx
      simp only [armFrom, List.mem_append, List.mem_map] at hx
      rcases hx with ⟨P, hP, rfl⟩ | hx
      · exact ⟨idx, i, by rw [pass_context ctx (fun run hk => at_delay hA run hk) P hP]; exact hA⟩
      · split at hx
        next ctx' f' hnext =>
          unfold passNext at hnext
          obtain ⟨P, hP, hh⟩ := Option.bind_eq_some_iff.mp hnext
          have hPc := pass_context ctx (fun run hk => at_delay hA run hk) P
              (List.mem_of_getLast? hP)
          obtain ⟨idx', i', hA'⟩ :=
            handoff_at lift1Output lift1Key hcb (by rw [hPc]; exact hA) hh
          exact armFrom_at hcb k hA' x hx
        next => simp at hx

end Pass

section Root

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-- **The OUT entry**: the arm's first pass is pass `0` of leg `0` of the bay's chain. -/
theorem out_at {ρ : Root} (ha : Tile.Construction.Dispatch.Anchor.AnchoredRoot code hcode hseed ρ)
    (hc : Tile.Construction.Dispatch.Anchor.CanonicalRoot code hcode ρ) (bay : Fin 3)
        (fork : EntryRef) :
    ∃ s, ρ.frame.turn.val = s % 4 ∧
      At code.tiles.length ρ bay s 0 0 (outCtx ρ bay fork) (ρ.bayFrame bay) := by
  obtain ⟨s, hs⟩ := Tile.Construction.Passes.Out.OutgoingFrames.bayFrame_eq ha hc bay
  have hturn : ρ.frame.turn.val = s % 4 := by
    have := congrArg (fun f : NativeFrame => f.turn.val) hs
    simp only [legFrame, Tile.Construction.Passes.Out.OutgoingFrames.bayLeg, Nat.zero_add] at this
    exact this
  refine ⟨s, hturn, ?_⟩
  refine ⟨by have := Tile.Construction.Passes.Out.OutgoingLegs.len_ge bay; omega, rfl, ?_, ?_, ?_⟩
  · show (ρ.bayWord bay fork).bits.length = _
    rw [bayWord_length, Tile.Construction.Dispatch.Cube.anchored_length ha,
        Tile.Construction.Model.PayloadScale.r5C_add_two]
  · rw [phi_zero]; simp [runBit, oddB, outCtx]
  · rw [Tile.Construction.Passes.Out.OutgoingLegs.seg_zero]
    refine ⟨rfl, ?_, rfl, Tile.Construction.Transport.BayWord.bayWord_bits ρ bay _⟩
    rw [hs]
    unfold fr; rw [legAt_zero]; rfl

/-- **Every piece of the arm satisfies `At`** at its frame. -/
theorem arm_at {ρ : Root} (ha : Tile.Construction.Dispatch.Anchor.AnchoredRoot code hcode hseed ρ)
    (hc : Tile.Construction.Dispatch.Anchor.CanonicalRoot code hcode ρ) (bay : Fin 3)
        (fork : EntryRef) :
    ∃ s, ρ.frame.turn.val = s % 4 ∧
      ∀ x ∈ arm ρ bay fork, ∃ idx i, At code.tiles.length ρ bay s idx i x.1.context x.2 := by
  obtain ⟨s, hs, hA⟩ := out_at ha hc bay fork
  exact ⟨s, hs, armFrom_at (canonical_cb hc) _ hA⟩

end Root

end Tile.Construction.Arm.Passes



end

end

-- source: Tile.Construction.Arm.Geometry
section

set_option autoImplicit false

noncomputable section

namespace Tile.Construction.Arm.Geometry

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Passes.Out.OutgoingSource (RunContext RunKind DelayRun NativeFrame SourcePiece Occurrence EntryRef)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root)

open Tile.Construction.Passes.Out.OutgoingLegs (segAt legAt len)

open Tile.Construction.Passes.Out.OutgoingFrames (legFrame)

open Tile.Construction.Model.ServiceInstallLayout (destination exitSide)

open Tile.Construction.Passes.Out.OutgoingEnvelope Tile.Construction.Arm.Passes

section At

variable {n : ℕ} {ρ : Root} {bay : Fin 3} {s idx i : ℕ} {f : NativeFrame} {P : SourcePiece}

/-- `At` fixes the frame constraint of the piece. -/
theorem at_frameCompatible (hturn : ρ.frame.turn.val = s % 4)
    (hA : At n ρ bay s idx i P.context f) : P.FrameCompatible f := by
  obtain ⟨hidx, -, -, -, hcl⟩ := hA
  unfold SourcePiece.FrameCompatible
  cases hseg : segAt bay idx with
  | out =>
      rw [hseg] at hcl
      obtain ⟨rfl, hfr, hkind, -⟩ := hcl
      obtain ⟨rfl, -, -⟩ := Tile.Construction.Passes.Out.OutgoingLegs.out_leg n bay hidx hseg
      rw [hkind]
      show f.turn = _
      rw [← ρ.frame_eq, hfr]
      apply Fin.ext
      show ((legAt n bay 0).j + s) % 4 = ρ.frame.turn.val
      rw [legAt_zero, hturn]
      simp [Tile.Construction.Passes.Out.OutgoingFrames.bayLeg]
  | lift =>
      rw [hseg] at hcl
      rcases hcl.2 with ⟨-, ⟨p, hp⟩, -⟩ | ⟨-, ⟨p, hp⟩, -⟩ | ⟨-, ⟨p, hp⟩, -⟩ <;> rw [hp] <;> trivial
  | trv j => rw [hseg] at hcl; obtain ⟨-, -, ⟨p, hp⟩, -⟩ := hcl; rw [hp]; trivial
  | dly j =>
      rw [hseg] at hcl
      obtain ⟨run, hctx, hfr, -⟩ := hcl
      rw [hctx]
      exact hfr
  | tdm j => rw [hseg] at hcl; obtain ⟨-, h3, p, hp, -⟩ := hcl; rw [hp]; trivial
  | tdn => rw [hseg] at hcl; obtain ⟨-, h3, p, hp, -⟩ := hcl; rw [hp]; trivial

/-- `At` words are nonempty. -/
theorem at_word_ne (hA : At n ρ bay s idx i P.context f) : P.context.word.bits ≠ [] := by
  intro h
  have hlen := hA.2.2.1
  rw [h] at hlen
  have := two_le_L n
  simp at hlen
  omega

end At

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-- **Every arm move is the move of an `O[ρ,bay]` occurrence.** -/
theorem armMoves_O {ρ : Root} (ha : Tile.Construction.Dispatch.Anchor.AnchoredRoot code hcode hseed
    ρ)
    (hc : Tile.Construction.Dispatch.Anchor.CanonicalRoot code hcode ρ) (bay : Fin 3)
        (fork : EntryRef)
    {m : Tile.Construction.Intake.DeliveryLinks.Move} (hm : m ∈ armMoves ρ bay fork) :
    ∃ x : Occurrence, O_at code hcode hseed ρ bay x ∧ x.position = m.1 ∧ x.tile = m.2 := by
  obtain ⟨s, hs, hat⟩ := arm_at ha hc bay fork
  unfold armMoves at hm
  obtain ⟨x, hx, hm⟩ := List.mem_flatMap.mp hm
  unfold Tile.Construction.Intake.DeliveryMoves.placed at hm
  obtain ⟨m0, hm0, rfl⟩ := List.mem_map.mp hm
  obtain ⟨j, hj, hjm⟩ := List.getElem_of_mem hm0
  obtain ⟨idx, i, hA⟩ := hat x hx
  refine ⟨mkOcc x.1 x.2 (at_frameCompatible hs hA) (at_word_ne hA) ⟨j, hj⟩,
    ⟨ha, hc, s, hs, idx, i, hA⟩, ?_, ?_⟩
  · show x.2.place ((x.1.moves x.2.turn)[j]'hj).1 = _
    rw [hjm]
  · show ((x.1.moves x.2.turn)[j]'hj).2 = _
    rw [hjm]

end Tile.Construction.Arm.Geometry



end

end

-- source: Tile.Construction.Intake.DeliveryOwnReceiverApart
section

set_option autoImplicit false

namespace Tile.Construction.Intake.DeliveryOwnReceiverApart

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Intake.ReceiverCube

open Tile.Construction.Intake.Bands Tile.Construction.Intake.OwnIntakeRet

open Tile.Construction.Intake.OwnIntakeCd Tile.Construction.Select.OwnClearance

open Tile.Construction.Chain.RetentionHome (Lz hz)

open Tile.Construction.Prefix.ReaderRetFrame (retBase)

open Tile.Construction.Model.ServiceInstallLayout (opp rotSide)

open Tile.Construction.Intake.DeliveryMoves

open Tile.Construction.Passes.Out.OutgoingSource (StringMove NativeFrame)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (CbpExit)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator

section Templates

open Tile.Construction.Prefix.Q6serGen (CKind chainTmpl)

open Tile.Construction.Passes.Out.BtermLiftJ (Pt)

end Templates

section Q6

end Q6

section Parts

open Tile.Construction.Prefix.Q6serGen (CKind chainTmpl)

open Tile.Construction.Chain.Chain (mtail qtail wtail)

end Parts

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

section Roles

open Tile.Construction.Prefix.Q6serGen (CKind chainTmpl)

open Tile.Construction.Chain.Chain (mtail qtail wtail)

theorem chainKey_lane (n : ℕ) (e : Tile.Construction.Probe.ScheduleIdx.IdxEntry)
    (he : e ∈ Tile.Construction.Probe.ScheduleIdx.chainIdx
        (Tile.Construction.Model.PayloadScale.r5C n) (Tile.Construction.Model.PayloadScale.r5M n)) :
    RoleLane n (Tile.Construction.Intake.LaneExtra.keyPos e.1) := by
  obtain ⟨part, hp, t, ht, hpt⟩ := chain_entry _ _ e he
  left
  refine ⟨part, hp, t, ht, ?_, ?_, ?_⟩ <;>
    simp only [Tile.Construction.Intake.LaneExtra.keyPos_0,
        Tile.Construction.Intake.LaneExtra.keyPos_1, Tile.Construction.Intake.LaneExtra.keyPos_2,
        hpt]

theorem completeS_roleLane (n : ℕ) {S : System 3 String} {s : Fin 4} {pl : S.Placement}
    (hmem : pl ∈ Tile.Construction.Probe.TailSchedule.completeScheduleS S s
        (Tile.Construction.Model.PayloadScale.r5C n)
      (Tile.Construction.Model.PayloadScale.r5M n) (Tile.Construction.Seed.MacroSeedWord.seedProbe
          n)) :
    RoleLane n pl.position := by
  rcases completeS_chain_or_low n hmem with ⟨e, he, hpos⟩ | hz
  · rw [hpos]; exact chainKey_lane n e he
  · exact Or.inr (Or.inl (by omega))

/-- **Every own receiver role is a lane point of `RoleLane` shape.** -/
theorem role_lane (context : ReceiverContext code) (r : ReceiverRole hcode hseed context) :
    ∃ q : Position 3, r.move.1 = context.place q ∧ RoleLane code.tiles.length q := by
  cases r with
  | q6 column index =>
    show ∃ q, ((context.q6Moves column).get index).1 = _ ∧ _
    obtain ⟨m,hm,hmeq⟩ : ∃ m ∈ context.q6Moves column, m = (context.q6Moves column).get index :=
      ⟨_,List.get_mem _ _,rfl⟩
    rw [← hmeq]
    unfold ReceiverContext.q6Moves at hm
    dsimp only at hm
    obtain ⟨mv,hmv,rfl⟩ := List.mem_map.mp hm
    obtain ⟨g, hg, hu⟩ := q6_piece_geom context.original.bits context.word_eq
      context.fields.fields_length column.val column.isLt hmv
    obtain ⟨c0,c1,c2⟩ := q6_station_coords context.original.bits.length column.val column.isLt mv.1
    have hlen : context.original.bits.length = Tile.Construction.Model.PayloadScale.r5C
        code.tiles.length + 2 := by
      rw [context.word_eq, ← receiverC_eq]
      exact context.fields.full_length
    have hcol : column.val < Tile.Construction.Model.PayloadScale.r5C code.tiles.length + 2 := by
      have := column.isLt; omega
    refine ⟨_, rfl, Or.inr (Or.inr (Or.inl ⟨g, hg, mv.1, hu, column.val, hcol, ?_, c1, c2⟩))⟩
    rw [c0]
  | chain index =>
    show ∃ q, (context.chainMoves.get index).1 = _ ∧ _
    obtain ⟨m,hm,hmeq⟩ : ∃ m ∈ context.chainMoves, m = context.chainMoves.get index :=
      ⟨_,List.get_mem _ _,rfl⟩
    rw [← hmeq]
    unfold ReceiverContext.chainMoves at hm
    obtain ⟨mv,hmv,rfl⟩ := List.mem_map.mp hm
    simp only [ReceiverContext.C,ReceiverContext.M,receiverC_eq,receiverM_eq] at hmv
    have hpos : mv.1 ∈ (Tile.Construction.Prefix.ProbeTailDrivers.walkMovesS context.side
        (Tile.Construction.Model.PayloadScale.r5C code.tiles.length)
            (Tile.Construction.Model.PayloadScale.r5M code.tiles.length)).map
          Prod.fst := List.mem_map_of_mem hmv
    rw [Tile.Construction.Probe.TailSim.walkMovesS_pos] at hpos
    obtain ⟨mv',hmv',heq⟩ := List.mem_map.mp hpos
    obtain ⟨e,he,hk⟩ := Tile.Construction.Probe.RegionBounds.walk_key hmv'
    have hpt : mv.1 = Tile.Construction.Intake.LaneExtra.keyPos e.1 := by
      rw [← hk, ← heq]
      funext i
      fin_cases i <;> rfl
    refine ⟨_, rfl, ?_⟩
    rw [hpt]
    exact chainKey_lane _ e he
  | probe row index =>
    show ∃ q, ((context.probeMoves hcode hseed row).get index).1 = _ ∧ _
    have hm := List.get_mem (context.probeMoves hcode hseed row) index
    unfold ReceiverContext.probeMoves at hm
    obtain ⟨pl,hpl,hpos⟩ := List.mem_map.mp hm
    unfold ReceiverContext.probeMoves
    rw [← hpos]
    have hrow : row.val < Tile.Construction.Probe.Word.val context.fields.ds + 1 := by
      have h := row.isLt
      simp only [ReceiverContext.height,receiverHeight_eq] at h
      rw [context.probe_eq,receiverProbe_eq,Tile.Construction.Intake.TailRuns.val_seedProbe]
      exact h
    have hmem := probe_mem_completeS _ _ _ _ _ row.val hrow pl hpl
    rw [show context.C = Tile.Construction.Model.PayloadScale.r5C _ from receiverC_eq _,
      show context.M = Tile.Construction.Model.PayloadScale.r5M _ from receiverM_eq _,
          context.probe_eq,
      receiverProbe_eq] at hmem
    exact ⟨_, rfl, completeS_roleLane _ hmem⟩
  | reset row index =>
    show ∃ q, ((context.resetMoves hcode hseed row).get index).1 = _ ∧ _
    have hm := List.get_mem (context.resetMoves hcode hseed row) index
    unfold ReceiverContext.resetMoves at hm
    obtain ⟨pl,hpl,hpos⟩ := List.mem_map.mp hm
    unfold ReceiverContext.resetMoves
    rw [← hpos]
    have hrow := row.isLt
    simp only [ReceiverContext.C,ReceiverContext.M,receiverC_eq,receiverM_eq,context.probe_eq,
      receiverProbe_eq] at hpl
    simp only [ReceiverContext.height,receiverHeight_eq] at hrow
    rw [← Tile.Construction.Intake.TailRuns.val_seedProbe] at hrow
    have hmem := reset_mem_completeS _ _ _ _ _ _ hrow pl hpl
    exact ⟨_, rfl, completeS_roleLane _ hmem⟩
  | apex index =>
    obtain ⟨q, -, hz, hpos⟩ := apexClaim_far context (.apex index) (Or.inl ⟨index, rfl⟩)
    exact ⟨q, hpos, Or.inr (Or.inl (by omega))⟩
  | claim =>
    obtain ⟨q, -, hz, hpos⟩ := apexClaim_far context .claim (Or.inr rfl)
    exact ⟨q, hpos, Or.inr (Or.inl (by omega))⟩
  | ret index =>
    obtain ⟨en, hen, he⟩ := ret_site context index
    refine ⟨_, he, Or.inr (Or.inl ?_)⟩
    have hb := Tile.Construction.Probe.RegionBounds.retTemplate_bounds (ret_cell_mem hen)
    simp only [Position.translate_apply, retBase, Tile.Checker.TreeStock.pos,
      Tile.Construction.Return.Generated.cellPos_two, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons]
    omega
  | cd index =>
    obtain ⟨c, hc, he⟩ := cd_site context index
    refine ⟨_, he, Or.inr (Or.inr (Or.inr ?_))⟩
    have hk : ((Tile.Construction.Model.PayloadScale.r5C code.tiles.length -
        Tile.Construction.Model.PayloadScale.r5M code.tiles.length : ℕ) : ℤ) +
        Tile.Construction.Model.PayloadScale.r5M code.tiles.length =
            Tile.Construction.Model.PayloadScale.r5C code.tiles.length := by
      exact_mod_cast Nat.sub_add_cancel (Tile.Construction.Model.PayloadScale.r5M_le_r5C
          code.tiles.length)
    have hcd := cdLane_of _ c hc
    obtain ⟨cx, cy, cz⟩ := c
    simp only [Position.translate_apply, retBase, Tile.Construction.Return.CdNativeJ.cdOff,
        Tile.Construction.Passes.Out.BtermLiftJ.P,
      Tile.Checker.TreeStock.pos, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons]
    have e0 : 32 * ((Tile.Construction.Model.PayloadScale.r5C code.tiles.length : ℤ) -
        Tile.Construction.Model.PayloadScale.r5M code.tiles.length) +
        (-32 * ((Tile.Construction.Model.PayloadScale.r5C code.tiles.length -
            Tile.Construction.Model.PayloadScale.r5M code.tiles.length : ℕ) : ℤ)
          + cx) = cx := by omega
    simp only at hcd
    convert hcd using 1 <;> omega

end Roles

section Cells

open Tile.Construction.Passes.Out.BtermLiftJ (Pt P cellsM headCell sh routeM)

variable {word : Tile.Construction.Passes.Out.OutgoingSource.WordVersion} {side : Fin 4}
    {odd : Bool} {start : ℕ}

end Cells

section Trunk

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root SourcePiece)

open Tile.Construction.Dispatch.Anchor (AnchoredRoot)

open Tile.Construction.Dispatch.Cube

open Tile.Construction.Passes.Out.BtermLiftJ (Pt P cellsM headCell)

variable {root : Root} (h : AnchoredRoot code hcode hseed root) (c : ReceiverContext code)
  (hf : root.frame = c.selectFrame hcode hseed)

include h hf

open Tile.Construction.Passes.Fan.Route (routeColumn point headPoints)

end Trunk

section SelectCells

open Tile.Construction.Passes.Out.BtermLiftJ (Pt P cellsM headCell sh)

open Tile.Construction.Prefix.Q6serGen (CKind chainTmpl)

end SelectCells

section Select

open Tile.Construction.Passes.Out.BtermLiftJ (Pt P cellsM headCell)

variable {G : (simulator code hcode hseed).State} {alpha : (code.system hcode).State}
  {cert : Tile.Construction.Passes.Cbp.Adm0.LineageCertificate code hcode hseed G alpha}
      {x : Position 2}
  {u : TileType 2 (GluePort code.Label)}

end Select

end

end Tile.Construction.Intake.DeliveryOwnReceiverApart



end

-- source: Tile.Construction.Arm.OwnReceiverApart
section

set_option autoImplicit false

namespace Tile.Construction.Arm.OwnReceiverApart

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Prefix.Source Tile.Construction.Passes.Out.OutgoingEnvelope

open Tile.Construction.Passes.Out.OutgoingLegs

open Tile.Construction.Passes.Out.OutgoingSource (Occurrence RunContext SourcePiece NativeFrame EntryRef)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root)

open Tile.Construction.Model.ServiceInstallLayout (destination exitSide opp rotSide gX gY)

open Tile.Construction.Passes.Out.OutgoingFrames (legFrame ptOf)

open Tile.Construction.Intake.DeliveryOwnReceiverApart (RoleLane role_lane)

noncomputable section

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

theorem rotSide_z (k : Fin 4) (v : Tile.Construction.Model.Scale.Pt) : (rotSide k v).2.2 =
    v.2.2 := by
  fin_cases k <;> rfl

/-- Odd Q6SER station cells are at height at most `11`
(`Tile.Construction.Prefix.StationCellBounds.qgeom_cell`). -/
theorem q6_low {g : ℕ} (hg : g < 7) {u : Position 3}
    (hu : u ∈ Tile.Construction.Prefix.Q6serGen.qgeom g) : u 2 ≤ 11 :=
  (Tile.Construction.Prefix.StationCellBounds.qgeom_cell hg hu).2.1

theorem roleLane_z {n : ℕ} {q : Position 3} (h : RoleLane n q) : q 2 ≤ 11 := by
  rcases h with ⟨part, -, t, ht, -, -, hz⟩ | h | ⟨g, hg, u, hu, j, -, -, -, hz⟩ | h
  · have hb := List.all_eq_true.mp (Tile.Construction.Intake.OutHeight.chainTmpl_z_le part.1) t ht
    simp only [decide_eq_true_eq] at hb
    omega
  · omega
  · have := q6_low hg hu; omega
  · obtain ⟨-, -, -, h4, -⟩ := h; omega

/-- **No arm move of a root of sender `x` sits on a receiver role of a context with receiver
`x`.** -/
theorem arm_ne_role_proof {ρ : Root} (ha : Tile.Construction.Dispatch.Anchor.AnchoredRoot code hcode hseed
    ρ)
    (hc : Tile.Construction.Dispatch.Anchor.CanonicalRoot code hcode ρ) (bay : Fin 3)
        (fork : EntryRef)
    (c : ReceiverContext code) (hrec : c.receiver = ρ.word.sender)
    (r : ReceiverRole hcode hseed c) :
    ∀ m ∈ Tile.Construction.Arm.Passes.armMoves ρ bay fork, m.1 ≠ r.move.1 := by
  intro m hm heq
  obtain ⟨x, hO, hpos, -⟩ := Tile.Construction.Arm.Geometry.armMoves_O ha hc bay fork hm
  have hrc := Tile.Construction.Intake.ReceiverCube.receiverCube c r
  rw [hrec, ← heq, ← hpos] at hrc
  rcases Tile.Construction.Arm.Cube.o_cube hO with hin | hin
  · obtain ⟨w, hw, hxw⟩ := o_home_high hO hin
    obtain ⟨q, hq, hrl⟩ := role_lane c r
    have hz := roleLane_z hrl
    rw [Tile.Construction.Intake.Bands.place_eq_at, hrec] at hq
    rw [hpos, heq, hq] at hxw
    have he := Tile.Construction.Intake.Bands.at_inj _ _ hxw
    have h2 := congrArg (fun v : Tile.Construction.Model.Scale.Pt => v.2.2) he
    simp only [rotSide_z] at h2
    omega
  · unfold Tile.Construction.Progress.FiniteEnvelope.InCube at hin
    rw [hin] at hrc
    exact Tile.Construction.Model.ServiceInstallLayout.destination_ne_source _
      (Tile.Construction.Model.ServiceInstallLayout.embed_injective hrc)

end

end Tile.Construction.Arm.OwnReceiverApart



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Arm in
open Tile.Construction.Arm.OwnReceiverApart in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Blocks in
open Tile.Simulation in
open Tile.Construction.Prefix.Source in
open Tile.Construction.Passes.Out.OutgoingEnvelope in
open Tile.Construction.Passes.Out.OutgoingLegs in
open Tile.Construction.Passes.Out.OutgoingSource (Occurrence RunContext SourcePiece NativeFrame EntryRef) in
open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root) in
open Tile.Construction.Model.ServiceInstallLayout (destination exitSide opp rotSide gX gY) in
open Tile.Construction.Passes.Out.OutgoingFrames (legFrame ptOf) in
open Tile.Construction.Intake.DeliveryOwnReceiverApart (RoleLane) in
theorem solution :
    ∀ {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1} {ρ : Root} (ha : Tile.Construction.Dispatch.Anchor.AnchoredRoot code hcode hseed
    ρ)
    (hc : Tile.Construction.Dispatch.Anchor.CanonicalRoot code hcode ρ) (bay : Fin 3)
        (fork : EntryRef)
    (c : ReceiverContext code) (hrec : c.receiver = ρ.word.sender)
    (r : ReceiverRole hcode hseed c),
    ∀ m ∈ Tile.Construction.Arm.Passes.armMoves ρ bay fork, m.1 ≠ r.move.1 :=
  @Tile.Construction.Arm.OwnReceiverApart.arm_ne_role_proof
end
