-- Prove2me | solution 1 for Tile.Construction.Arm.WholeArmConsistent.adjacent_source_ne
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-25T22:30:51.425276+00:00
-- url     : https://prove2.me/submissions/25632e2e-ae82-4fc0-b971-b559e39b9f82

import Definitions.hex_81.hex_13.Def_Tile_Construction_Passes_Delay_LegCrossConsistent_grp
import Theorems.hex_79.hex_05.Thm_Tile_Construction_Travel_AdjacentConsistent_travel_RS
import Theorems.hex_bc.hex_d3.Thm_Tile_Construction_Passes_Lift_PaintLiftGeom_lift1_pass_cells
import Theorems.hex_31.hex_0e.Thm_Tile_Construction_Travel_TrvCodebook_codebook
import Theorems.hex_f1.hex_48.Thm_Tile_Construction_Passes_Delay_Cube_delay_moves_box
import Theorems.hex_69.hex_80.Thm_Tile_Construction_Passes_Out_OutgoingEnvelope_std_piece_box
import Definitions.hex_2d.hex_36.Def_Tile_Construction_Transport_PieceBoxStations
import Theorems.hex_d6.hex_59.Thm_Tile_Construction_Passes_Delay_TurnConsistent_delay_travel_legs_source_ne
import Theorems.hex_b7.hex_98.Thm_Tile_Construction_Arm_AdjacentConsistent_travel_tdm_legs_source_ne
import Theorems.hex_10.hex_94.Thm_Tile_Construction_Passes_Delay_LegCrossConsistent_travel_delay_legs_source_ne
import Theorems.hex_c9.hex_af.Thm_Tile_Construction_Passes_Delay_LegCrossConsistent_tdm_delay_legs_source_ne
import Theorems.hex_03.hex_73.Thm_Tile_Construction_Passes_Lift_PaintLiftGeom_copy_pass_cells
import Theorems.hex_d0.hex_d7.Thm_Tile_Construction_Passes_Out_LiftConsistent_actual_bterm_nextLift_piece_ne
import Theorems.hex_d7.hex_37.Thm_Tile_Construction_Passes_Tdm_ShearBoundaryConsistent_travel_tdn_bits_local_ne
import Theorems.hex_dc.hex_26.Thm_Tile_Construction_Passes_Out_LiftConsistent_actual_outStation_nextLift_piece_ne
import Theorems.hex_cc.hex_6f.Thm_Tile_Construction_Travel_J_allShapesT
import Theorems.hex_fd.hex_36.Thm_Tile_Construction_Passes_Out_Word_bterm_output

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

-- source: Tile.Construction.Passes.Lift.Lift1JBase
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.Lift1J

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lft1Control

open Tile.Construction.Passes.Lift.Lft1Spelling (StoreEdge GuidePort northPortSpell guidePortSpell paritySpell resetStartSpell transitionOf)

section Mirror

open Tile.Construction.Passes.Lift.Lft1Reader (Role readerPos)

end Mirror

section Store

open Tile.Construction.Passes.Lift.Lft1Store (storeX sourceStartY sourceStoreY northRunCount)

end Store

section Station

open Tile.Construction.Passes.Lift.Lft1Store (storeX sourceStartY sourceStoreY northRunCount)

open Tile.Construction.Passes.Lift.Lft1Return (returnPoints returnPoint predecessor successor)

open Tile.Construction.Passes.Lift.Lft1Station (northShift crossesDown crossesIn)

open Tile.Construction.Passes.Fan.StructuralGuide (toward thisPoint prevPoint nextPoint)

end Station

section Shear

variable (base : LL → String)

end Shear

open Tile.Construction.Passes.Out.BtermLiftJ (dirs mv dv P)

open Tile.Construction.Passes.Fan.StructuralGuide (toward thisPoint prevPoint)

attribute [local irreducible] stockG

theorem P_P3 (q : Position 3) : P (P3 q) = q := by
  funext i
  fin_cases i <;> rfl

end Tile.Construction.Passes.Lift.Lift1J



end

-- source: Tile.Construction.Passes.Out.BtermLiftJ
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Out.BtermLiftJ

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.SelectKeyedRoute

section Good

variable {L : Type} [DecidableEq L] (S : System 3 L)

variable {S}

end Good

theorem tail_geom : tailC.Nodup ∧ (∀ c ∈ tailC, 0 ≤ c.1 ∧ c.1 ≤ 1) ∧
    ((0, 2, 0) : Pt) ∉ tailC ∧ ((0, 8, 6) : Pt) ∉ tailC ∧ ∀ c ∈ segC .first, c ∉ tailC := by
  decide

theorem seg_geom (ph : Phase) : (segC ph).Nodup ∧
    (∀ c ∈ segC ph, -32 ≤ c.1 ∧ c.1 ≤ 1 ∧ (c.1 ≤ -30 → c.2 = (8, 5)) ∧
      (0 ≤ c.1 → c.2 ≠ (8, 5))) ∧
    ((0, 8, 6) : Pt) ∉ segC ph ∧ ((0, 2, 0) : Pt) ∉ segC ph := by
  cases ph <;> decide +kernel

theorem head_geom : headC.Nodup ∧ (∀ c ∈ headC, -2 ≤ c.1 ∧ c.1 ≤ 2 ∧ c.2 ≠ (8, 5)) ∧
    ((0, 8, 4) : Pt) ∉ headC := by
  decide

theorem map_fst_toMove (s : Pt) (l : List (Pt × RT)) :
    (l.map (toMove s)).map Prod.fst = (l.map Prod.fst).map (fun c => P (c + s)) := by
  simp [toMove, List.map_map, Function.comp_def]

theorem segsM_fst : ∀ k, (segsM k).map Prod.fst = (segsC k).map P
  | 0 => rfl
  | k + 1 => by
    rw [segsM, segsC, List.map_append, List.map_append, segsM_fst k, map_fst_toMove,
      List.map_map]
    rfl

theorem mem_segsC {c : Pt} : ∀ {k : ℕ}, c ∈ segsC k →
    ∃ j, 1 ≤ j ∧ j ≤ k ∧ ∃ c0 ∈ segC .middle, c = c0 + sh j
  | 0, h => by simp [segsC] at h
  | k + 1, h => by
    rw [segsC, List.mem_append, List.mem_map] at h
    rcases h with ⟨c0, hc0, rfl⟩ | h
    · exact ⟨k + 1, by omega, le_rfl, c0, hc0, rfl⟩
    · obtain ⟨j, h1, h2, c0, hc0, rfl⟩ := mem_segsC h
      exact ⟨j, h1, by omega, c0, hc0, rfl⟩

section Joint

variable {L' : Type} [DecidableEq L']

end Joint

end Tile.Construction.Passes.Out.BtermLiftJ



end

-- source: Tile.Construction.Passes.Lift.Lift1J
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.Lift1J

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lft1Control

open Tile.Construction.Passes.Lift.Lft1Spelling (StoreEdge GuidePort northPortSpell guidePortSpell paritySpell resetStartSpell transitionOf)

open Tile.Construction.Passes.Out.BtermLiftJ (dirs mv dv P)

open Tile.Construction.Passes.Fan.StructuralGuide (toward thisPoint prevPoint)

attribute [local irreducible] stockG

open Tile.Construction.Passes.Out.BtermLiftJ (GoodStep GoodRoute)

section Route

variable {L' : Type} [DecidableEq L']

end Route

section Joint

variable {L' : Type} [DecidableEq L']

end Joint

section Driver

open Tile.Construction.Passes.Driver (Driver)

variable {L' : Type} [DecidableEq L']

end Driver

theorem annotate_map : ∀ (pr : Pt) (L : List MoveL),
    (annotate pr L).map (fun en => (P en.c, en.t)) = L
  | _, [] => rfl
  | pr, m :: rest => by simp [annotate, P_P3, annotate_map]

theorem ents_map (p : Parity) (b w : Bool) :
    (ents p b w).map (fun en => (P en.c, en.t)) = stationL p b w := annotate_map _ _

section SourcePass

open Tile.Construction.Passes.Lift.Lft1Shear (shearGo shearMoves shifted crossesUp crossesDown crossedGlue beforeBridge afterBridge bridgeMoves stationAt stationRun shearedPass orderedPass)

end SourcePass

section Seam

open Tile.Construction.Labels.StringReplaceCertificate

end Seam

end Tile.Construction.Passes.Lift.Lift1J



end

-- source: Tile.Construction.Travel.J
section

set_option autoImplicit false

namespace Tile.Construction.Travel.J

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Travel.TrvControl

open Tile.Construction.Travel.TrvSpelling (StoreEdge GuidePort northPortSpell guidePortSpell paritySpell resetStartSpell transitionOf)

open Tile.Construction.Passes.Lift.Lift1J (LL relabel relabelMove spellW tile2L readerTileL readerPieceL startTileL startSecondTileL bridgeStartTileL northCornerTileL northRunTileL evenTerminalL oddTerminalL rawStorePieceL storeBridgeL changedStoreTileL nativeStorePieceL returnTileL returnBridgeL changedReturnTileL nativeReturnPathL evenLoTailL oddLoTailL changedLoTileL loPieceL nativeReturnPieceL nativeStationPieceL guideTileL guidePieceL forkTileL stationPieceL)

section Mirror

open Tile.Construction.Travel.TrvReader (Role readerPos)

theorem readerTile_eqT (p : Parity) (s : State) (b : Bool) (r : Role) :
    Tile.Construction.Travel.TrvReader.readerTile p s b r =
      relabel (spellT p s b) (readerTileL b (roleL r)) := by
  funext e
  cases r <;> cases b <;>
    simp only [Tile.Construction.Travel.TrvReader.readerTile, readerTileL, relabel, roleL] <;>
    split_ifs <;> rfl

theorem readerPiece_eqT (p : Parity) (s : State) (b : Bool) :
    Tile.Construction.Travel.TrvReader.readerPiece p s b =
      (readerPieceL b).map (relabelMove (spellT p s b)) := by
  simp only [Tile.Construction.Travel.TrvReader.readerPiece, readerPieceL, List.map_map]
  simp only [List.map_cons, List.map_nil, Function.comp_apply, relabelMove, readerTile_eqT]
  cases b <;> rfl

theorem relabel_tile2T (g : LL → String) (d₁ : Direction 3) (g₁ : LL) (d₂ : Direction 3)
    (g₂ : LL) :
    relabel g (tile2L d₁ g₁ d₂ g₂) =
      Tile.Construction.Travel.TrvStore.tile2 d₁ (g g₁) d₂ (g g₂) := by
  funext e
  simp only [relabel, tile2L, Tile.Construction.Travel.TrvStore.tile2]
  split_ifs <;> rfl

theorem rawStorePiece_eqT (p : Parity) (s : State) (b : Bool) :
    Tile.Construction.Travel.TrvStore.rawStorePiece p s b =
      (rawStorePieceL p b (written s b)).map (relabelMove (spellT p s b)) := by
  cases p <;>
  simp [Tile.Construction.Travel.TrvStore.rawStorePiece, rawStorePieceL, relabelMove,
    Tile.Construction.Travel.TrvStore.startTile, startTileL,
    Tile.Construction.Travel.TrvStore.startSecondTile, startSecondTileL,
    Tile.Construction.Travel.TrvStore.bridgeStartTile, bridgeStartTileL,
    Tile.Construction.Travel.TrvStore.northCornerTile, northCornerTileL,
    Tile.Construction.Travel.TrvStore.northRunTile, northRunTileL,
    Tile.Construction.Travel.TrvStore.evenTerminal, evenTerminalL,
    Tile.Construction.Travel.TrvStore.oddTerminal, oddTerminalL,
    Tile.Construction.Travel.TrvStore.storeX, Tile.Construction.Passes.Lift.Lft1Store.storeX,
    relabel_tile2T, spellT, spellW, baseT, baseT.storeEdgeT, Function.comp_def]

end Mirror

section Station

open Tile.Construction.Passes.Fan.StructuralGuide (toward thisPoint prevPoint nextPoint)

theorem northShift_eqT : Tile.Construction.Travel.TrvStation.northShift =
    Tile.Construction.Passes.Lift.Lft1Station.northShift := rfl

theorem sourceStoreY_eqT : Tile.Construction.Travel.TrvStore.sourceStoreY =
    Tile.Construction.Passes.Lift.Lft1Store.sourceStoreY := rfl

theorem storeX_eqT : Tile.Construction.Travel.TrvStore.storeX =
    Tile.Construction.Passes.Lift.Lft1Store.storeX := rfl

theorem changedStoreTile_eqT (p : Parity) (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 LL) :
    relabel (spellT p s b) (changedStoreTileL p (written s b) q t) =
      Tile.Construction.Travel.TrvStation.changedStoreTile p s b q (relabel (spellT p s b) t) := by
  funext e
  simp only [relabel, changedStoreTileL, Tile.Construction.Travel.TrvStation.changedStoreTile,
    Tile.Construction.Travel.TrvStore.storeX, Tile.Construction.Passes.Lift.Lft1Store.storeX]
  split_ifs <;> rfl

theorem storeBridge_eqT (p : Parity) (s : State) (b : Bool) :
    Tile.Construction.Travel.TrvStation.storeBridge p s b =
      relabelMove (spellT p s b) (storeBridgeL p (written s b)) := by
  simp only [Tile.Construction.Travel.TrvStation.storeBridge, storeBridgeL, relabelMove,
    relabel_tile2T, Tile.Construction.Travel.TrvStore.storeX,
    Tile.Construction.Passes.Lift.Lft1Store.storeX]
  rfl

theorem nativeStorePiece_eqT (p : Parity) (s : State) (b : Bool) :
    Tile.Construction.Travel.TrvStation.nativeStorePiece p s b =
      (nativeStorePieceL p b (written s b)).map (relabelMove (spellT p s b)) := by
  rw [Tile.Construction.Travel.TrvStation.nativeStorePiece, rawStorePiece_eqT, nativeStorePieceL,
    List.flatMap_map, List.map_flatMap]
  congr 1
  funext m
  obtain ⟨q, t⟩ := m
  simp only [relabelMove, storeX_eqT, sourceStoreY_eqT, northShift_eqT]
  split_ifs with h <;>
    simp_all [relabelMove, changedStoreTile_eqT, storeBridge_eqT]

/-- The TRAVEL return path, re-indexed over the LIFT_1 return geometry.  This
is a definitional restatement: the TRAVEL and LIFT_1 return helpers have the
same bodies over the same `Tile.Construction.Passes.Delay.Return` list. -/
theorem nativeReturnPath_liftForm (p : Parity) (s : State) (b : Bool) :
    Tile.Construction.Travel.TrvStation.nativeReturnPath p s b =
      (List.finRange
          (Tile.Construction.Passes.Lift.Lft1Return.returnPoints p (written s b)).length).flatMap
        fun i =>
          let q := Tile.Construction.Passes.Lift.Lft1Return.returnPoint p (written s b) i
          let translated :=
            (Tile.Construction.Travel.TrvStation.northShift
                (Tile.Construction.Travel.TrvStore.sourceStoreY (written s b))
                (pos q.1 q.2.1 q.2.2),
              trvChangedReturnTileL p s b i)
          if Tile.Construction.Passes.Lift.Lft1Station.crossesDown p (written s b) i then
            [translated, Tile.Construction.Travel.TrvStation.returnBridge p s b]
          else [translated] := rfl

theorem nativeReturnPath_eqT (p : Parity) (s : State) (b : Bool) :
    Tile.Construction.Travel.TrvStation.nativeReturnPath p s b =
      (nativeReturnPathL p (written s b)).map (relabelMove (spellT p s b)) := by
  rw [nativeReturnPath_liftForm, nativeReturnPathL, List.map_flatMap]
  congr 1
  funext i
  have ht : relabel (spellT p s b) (changedReturnTileL p (written s b) i) =
      trvChangedReturnTileL p s b i := by
    funext e
    simp only [relabel, changedReturnTileL, returnTileL, trvChangedReturnTileL]
    split_ifs <;> rfl
  simp only [northShift_eqT, sourceStoreY_eqT]
  split_ifs with h
  · simp_all [List.map_cons, List.map_nil, relabelMove, ht, returnBridgeL,
      Tile.Construction.Travel.TrvStation.returnBridge, relabel_tile2T,
      spellT, spellW, baseT]
  · simp_all [List.map_cons, List.map_nil, relabelMove, ht]

theorem changedLoTile_eqT (p : Parity) (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 LL) :
    relabel (spellT p s b) (changedLoTileL q t) =
      Tile.Construction.Travel.TrvStation.changedLoTile p s b q (relabel (spellT p s b) t) := by
  funext e
  simp only [relabel, changedLoTileL, Tile.Construction.Travel.TrvStation.changedLoTile]
  split_ifs <;> rfl

theorem loTail_eqT (p : Parity) (s : State) (b : Bool) :
    (if p = .odd then Tile.Construction.Travel.TrvReturn.oddLoTail p s b
      else Tile.Construction.Travel.TrvReturn.evenLoTail p s b) =
      (if p = .odd then oddLoTailL else evenLoTailL).map (relabelMove (spellT p s b)) := by
  cases p <;>
    simp only [Tile.Construction.Travel.TrvReturn.oddLoTail, oddLoTailL,
      Tile.Construction.Travel.TrvReturn.evenLoTail, evenLoTailL, List.map_cons, List.map_nil,
      relabelMove, relabel_tile2T, reduceCtorEq, if_true, if_false] <;> rfl

theorem nativeReturnPiece_eqT (p : Parity) (s : State) (b : Bool) :
    Tile.Construction.Travel.TrvStation.nativeReturnPiece p s b =
      (nativeReturnPieceL p (written s b)).map (relabelMove (spellT p s b)) := by
  rw [Tile.Construction.Travel.TrvStation.nativeReturnPiece, nativeReturnPieceL, List.map_append,
    nativeReturnPath_eqT, loTail_eqT, loPieceL, List.map_map, List.map_map]
  congr 1
  congr 1
  funext m
  simp only [Function.comp_apply, relabelMove, changedLoTile_eqT]

/-- **The source TRAVEL station is the unsheared LIFT_1 local station**:
`Tile.Construction.Travel.TrvStation.stationPiece p s b` is
`Tile.Construction.Passes.Lift.Lift1J.stationPieceL` of shape `(p, b, written s b)` spelled in the
TRAVEL context `(p, s, b)`. -/
theorem stationPiece_eqT (p : Parity) (s : State) (b : Bool) :
    Tile.Construction.Travel.TrvStation.stationPiece p s b =
      (stationPieceL p b (written s b)).map (relabelMove (spellT p s b)) := by
  rw [Tile.Construction.Travel.TrvStation.stationPiece, stationPieceL,
    Tile.Construction.Travel.TrvStation.nativeStationPiece, nativeStationPieceL]
  simp only [List.map_append, readerPiece_eqT, nativeStorePiece_eqT, nativeReturnPiece_eqT]
  congr 1
  · congr 1
    simp only [Tile.Construction.Travel.TrvGuide.guidePiece, guidePieceL, List.map_map]
    congr 1
    funext i
    simp only [Function.comp_apply, relabelMove, Prod.mk.injEq, true_and]
    funext e
    simp only [relabel, guideTileL, Tile.Construction.Travel.TrvGuide.guideTile]
    split_ifs <;> simp_all [spellT, spellW, baseT, baseT.guidePortT,
      Tile.Construction.Travel.TrvGuide.incoming, Tile.Construction.Travel.TrvGuide.outgoing,
      Tile.Construction.Passes.Lift.Lft1Guide.incoming,
          Tile.Construction.Passes.Lift.Lft1Guide.outgoing] <;>
      split_ifs <;> rfl
  · simp only [List.map_cons, List.map_nil, relabelMove, List.cons.injEq, Prod.mk.injEq,
      true_and, and_true]
    funext e
    simp only [relabel, forkTileL, Tile.Construction.Travel.TrvStation.forkTile]
    split_ifs <;> rfl

end Station

open Tile.Construction.Passes.Out.BtermLiftJ (dirs mv dv P)

open Tile.Construction.Passes.Lift.Lift1J (Ent P3 dirTo annotate parentC inLab isPriv isCur isNxt guideInDir dirF loTileL recvF tileEqB allLab inOK faceOK readGuardC exitGuardC exitCell exitDir exitLab stepOK stationCk privLabs FaceF guardSet)

open Tile.Construction.Passes.Out.BtermLiftJ (GoodStep GoodRoute)

attribute [local irreducible] stockG

section Joint

variable {L' : Type} [DecidableEq L']

end Joint

section Driver

open Tile.Construction.Passes.Driver (Driver)

variable {L' : Type} [DecidableEq L']

end Driver

open Tile.Construction.Passes.Lift.Lift1J (P_P3 annotate_map)

theorem entsT_map (p : Parity) (b w : Bool) :
    (entsT p b w).map (fun en => (P en.c, en.t)) = stationPieceL p b w := annotate_map _ _

section Route

open Tile.Construction.Travel.TrvRoute (point prior)

open Tile.Construction.Passes.Delay.StructuralRouteGeometry (tailPoints lowerPoints headPoints)

open Tile.Construction.Family.SelectKeyedRoute (Port Phase Role sourceFaces)

end Route

section RouteJ

open Tile.Construction.Family.SelectKeyedRoute (Port Role sourceFaces)

open Tile.Construction.Passes.Out.BtermLiftJ (blockersL cellsM luTile luEntry toMove sh bodyM headCell)

variable {L' : Type} [DecidableEq L']

end RouteJ

section Seams

open Tile.Construction.Travel.TrvKey (Key Mode receiver)

open Tile.Construction.Travel.TrvRoute (nextLaunch trvLaunch tdnLaunch resetStart)

end Seams

end Tile.Construction.Travel.J



end

-- source: Tile.Construction.Passes.Lift.PaintLiftGeom
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.PaintLiftGeom

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lft1Control (State step written initial)

open Tile.Construction.Passes.Lift.Lft1Shear (shearedPass)

open Tile.Construction.Passes.Lift.Lft1Route (RouteKey)

open Tile.Construction.Passes.Lift.CopyFamily (Pass Mode identityState)

open Tile.Construction.Passes.Out.BtermLiftJ (P)

open Tile.Construction.Passes.Lift.Lift1J (Parity P3 stationL tx relabelMove ents_map)

open Tile.Construction.Passes.Lift.Lift1RouteJ (routeR TR LoR WR HR txR MoveR)

open Tile.Construction.Chain.LiftOutBox (stations route sx liftSt liftPre liftSegE liftSegW liftHead liftPass)

open Tile.Construction.Passes.Lift.PaintChain

open Tile.Construction.Passes.Lift.PaintLiftStation (stationsAt)

open Tile.Construction.Passes.Lift.PaintLiftCopy (copyStationsAt)

noncomputable section

/-- **The sheared local station sits on the generated station template.** -/
theorem station_cells (p : Parity) (b w : Bool) :
    (stationL p b w).map cellOf = liftSt (tabOdd p) b w := by
  cases p <;> cases b <;> cases w <;> decide +kernel

theorem shapes_length (p : Parity) : ∀ (bits : List Bool) (s : State),
    (shapes p s bits).length = bits.length
  | [], _ => rfl
  | b :: w, s => by simp [shapes, shapes_length p w (step s b)]

theorem tb_cells (odd : Bool) : TR.map cellOf = (liftPre odd).map (sx 31) := by
  cases odd <;> decide +kernel

theorem segE_cells (odd : Bool) : (LoR true ++ WR).map cellOf = (liftSegE odd).map (sx 31) := by
  cases odd <;> decide +kernel

theorem segW_cells (odd : Bool) : (LoR false ++ WR).map cellOf = (liftSegW odd).map (sx 31) := by
  cases odd <;> decide +kernel

theorem head_cells (odd : Bool) : HR.map cellOf = (liftHead odd).map (sx (-1)) := by
  cases odd <;> decide +kernel

theorem txR_cells (d : ℤ) (X : List MoveR) :
    (X.map (txR d)).map cellOf = (X.map cellOf).map (sx d) := by
  simp only [List.map_map]
  rfl

theorem sx_sx (d d' : ℤ) (c : Tile.Construction.Model.Scale.Pt) : sx d (sx d' c) =
    sx (d' + d) c := by
  simp only [sx]
  refine Prod.ext ?_ rfl
  simp only
  ring

theorem flatMap_congr_mem {α β : Type} (L : List α) (f g : α → List β)
    (h : ∀ a ∈ L, f a = g a) : L.flatMap f = L.flatMap g := by
  induction L with
  | nil => rfl
  | cons a L ih =>
      simp only [List.flatMap_cons, h a (by simp)]
      rw [ih (fun x hx => h x (by simp [hx]))]

theorem sx_shift (L : List Tile.Construction.Model.Scale.Pt) (d d' e : ℤ) (h : d' + d = e) :
    (L.map (sx d')).map (sx d) = L.map (sx e) := by
  rw [List.map_map]
  apply List.map_congr_left
  intro c _
  simp only [Function.comp, sx_sx, h]

theorem blk_true_cells (odd : Bool) (i : ℕ) :
    (blk true i).map cellOf = (liftSegE odd).map (sx (32 * ((i + 1 : ℕ) : ℤ) - 1)) := by
  rw [blk, txR_cells, segE_cells, sx_shift]
  push_cast
  ring

theorem blk_false_cells (odd : Bool) (i : ℕ) :
    (blk false i).map cellOf = (liftSegW odd).map (sx (32 * ((i : ℤ) + 1) - 1)) := by
  rw [blk, txR_cells, segW_cells, sx_shift]
  ring

/-- **The sheared local route over `n ≥ 1` stations sits on the generated route.** -/
theorem route_cells (odd : Bool) (n : ℕ) (hn : 1 ≤ n) :
    (routeR n).map cellOf = route (liftPre odd) (liftSegE odd) (liftSegW odd) (liftHead odd) n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hr : (List.range (m + 1)).reverse = m :: (List.range m).reverse := by
    rw [List.range_succ, List.reverse_append]
    rfl
  have hT : (TR.map (txR (32 * ((m + 1 : ℕ) : ℤ) - 32))).map cellOf =
      (liftPre odd).map (sx (32 * ((m + 1 : ℕ) : ℤ) - 1)) := by
    rw [txR_cells, tb_cells, sx_shift]
    ring
  have hW : ((List.range m).reverse.flatMap fun i => blk (decide (i + 1 = m + 1)) i).map cellOf =
      (List.range (m + 1 - 1)).reverse.flatMap fun (k : ℕ) =>
        (liftSegW odd).map (sx (32 * ((k : ℤ) + 1) - 1)) := by
    rw [Nat.add_sub_cancel, List.map_flatMap]
    apply flatMap_congr_mem
    intro i hi
    have hi' : i < m := List.mem_range.mp (List.mem_reverse.mp hi)
    have hne : decide (i + 1 = m + 1) = false := decide_eq_false (by omega)
    rw [hne, blk_false_cells]
  have hE : (blk (decide (m + 1 = m + 1)) m).map cellOf =
      (liftSegE odd).map (sx (32 * ((m + 1 : ℕ) : ℤ) - 1)) := by
    rw [decide_eq_true rfl, blk_true_cells]
  have hR : routeR (m + 1) = TR.map (txR (32 * ((m + 1 : ℕ) : ℤ) - 32)) ++
      (blk (decide (m + 1 = m + 1)) m ++
        (List.range m).reverse.flatMap fun i => blk (decide (i + 1 = m + 1)) i) ++ HR := by
    rw [routeR, hr, List.flatMap_cons]
    rfl
  rw [hR, List.map_append, List.map_append, List.map_append, hT, hE, hW, head_cells odd, route]
  simp only [List.append_assoc]

end

end Tile.Construction.Passes.Lift.PaintLiftGeom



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

theorem ptOf_translate (v p : Position 3) :
    ptOf (Position.translate v p) = (v 0 + p 0, v 1 + p 1, v 2 + p 2) := rfl

end Pieces

end Tile.Construction.Passes.Delay.Cube



end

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

end Tile.Construction.Passes.Out.OutgoingLegs



end

-- source: Tile.Construction.Transport.PieceBoxRoutes
section

set_option autoImplicit false

noncomputable section

namespace Tile.Construction.Transport.PieceBoxRoutes

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.Cube (InBox ptOf_translate)

open Tile.Construction.Passes.Out.OutgoingFrames (ptOf)

open Tile.Construction.Passes.Out.OutgoingSource (SourcePiece)

theorem ptOf_P (c : Tile.Construction.Passes.Out.BtermLiftJ.Pt) :
    ptOf (Tile.Construction.Passes.Out.BtermLiftJ.P c) = c := rfl

/-- A block cell with `x ∈ [lo, hi]` and the R1 `y, z` range, shifted along `x`. -/
theorem shift_box {c s : Tile.Construction.Passes.Out.BtermLiftJ.Pt} {lo hi X : ℤ}
    (hc : lo ≤ c.1 ∧ c.1 ≤ hi)
    (hyz : -1 ≤ c.2.1 ∧ c.2.1 ≤ 25 ∧ -8 ≤ c.2.2 ∧ c.2.2 ≤ 18) (hs : s.2 = (0, 0))
    (h1 : -3 ≤ lo + s.1) (h2 : hi + s.1 ≤ 32 * X) :
    StdBox X (c + s) := by
  obtain ⟨a, b, z⟩ := c
  obtain ⟨s1, s2, s3⟩ := s
  simp only [Prod.mk.injEq] at hs
  obtain ⟨rfl, rfl⟩ := hs
  simp only [StdBox, InBox, Prod.mk_add_mk] at *
  omega

/-- `shift_box` for a placed block cell `P (c + s)`. -/
theorem shift_boxP {c s : Tile.Construction.Passes.Out.BtermLiftJ.Pt} {lo hi X : ℤ}
    (hc : lo ≤ c.1 ∧ c.1 ≤ hi)
    (hyz : -1 ≤ c.2.1 ∧ c.2.1 ≤ 25 ∧ -8 ≤ c.2.2 ∧ c.2.2 ≤ 18) (hs : s.2 = (0, 0))
    (h1 : -3 ≤ lo + s.1) (h2 : hi + s.1 ≤ 32 * X) :
    StdBox X (ptOf (Tile.Construction.Passes.Out.BtermLiftJ.P (c + s))) := by
  rw [ptOf_P]; exact shift_box hc hyz hs h1 h2

section Bterm

open Tile.Construction.Passes.Out.BtermLiftJ

/-- The `y, z` extents of the four fixed blocks of the keyed return. -/
theorem bt_yz : ∀ c ∈ tailC ++ segC .first ++ segC .middle ++ headC,
    -1 ≤ c.2.1 ∧ c.2.1 ≤ 25 ∧ -8 ≤ c.2.2 ∧ c.2.2 ≤ 18 := by
  decide +kernel

theorem mem_segsM {k : ℕ} {m} (hm : m ∈ segsM k) :
    ∃ j, 1 ≤ j ∧ j ≤ k ∧ ∃ x ∈ segPiece .middle, m = toMove (sh j) x := by
  induction k with
  | zero => simp [segsM] at hm
  | succ k ih =>
    rw [segsM, List.mem_append] at hm
    rcases hm with hm | hm
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hm
      exact ⟨k + 1, by omega, le_rfl, x, hx, rfl⟩
    · obtain ⟨j, h1, h2, x, hx, rfl⟩ := ih hm
      exact ⟨j, h1, by omega, x, hx, rfl⟩

theorem sh_snd (k : ℕ) : (sh k).2 = (0, 0) := rfl

theorem sh_fst (k : ℕ) : (sh k).1 = 32 * (k : ℤ) - 1 := rfl

/-- **The keyed OUT return over `k + 1` stations lies in the pass box of length `k + 1`.** -/
theorem bodyM_box (k : ℕ) {m} (hm : m ∈ bodyM k) :
    StdBox ((k : ℤ) + 1) (ptOf m.1) := by
  have hT : ∀ c ∈ tailC, -1 ≤ c.2.1 ∧ c.2.1 ≤ 25 ∧ -8 ≤ c.2.2 ∧ c.2.2 ≤ 18 :=
    fun c hc => bt_yz c (by simp only [List.mem_append]; tauto)
  have hF : ∀ c ∈ segC .first, -1 ≤ c.2.1 ∧ c.2.1 ≤ 25 ∧ -8 ≤ c.2.2 ∧ c.2.2 ≤ 18 :=
    fun c hc => bt_yz c (by simp only [List.mem_append]; tauto)
  have hM : ∀ c ∈ segC .middle, -1 ≤ c.2.1 ∧ c.2.1 ≤ 25 ∧ -8 ≤ c.2.2 ∧ c.2.2 ≤ 18 :=
    fun c hc => bt_yz c (by simp only [List.mem_append]; tauto)
  have hH : ∀ c ∈ headC, -1 ≤ c.2.1 ∧ c.2.1 ≤ 25 ∧ -8 ≤ c.2.2 ∧ c.2.2 ≤ 18 :=
    fun c hc => bt_yz c (by simp only [List.mem_append]; tauto)
  simp only [bodyM, List.mem_append] at hm
  rcases hm with hm | hm | hm | hm
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hm
    have hc : x.1 ∈ tailC := List.mem_map_of_mem hx
    exact shift_boxP (tail_geom.2.1 _ hc) (hT _ hc) (sh_snd _) (by rw [sh_fst]; push_cast; omega)
      (by rw [sh_fst]; push_cast; omega)
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hm
    have hc : x.1 ∈ segC .first := List.mem_map_of_mem hx
    have hg := (seg_geom .first).2.1 _ hc
    exact shift_boxP ⟨hg.1, hg.2.1⟩ (hF _ hc) (sh_snd _) (by rw [sh_fst]; push_cast; omega)
      (by rw [sh_fst]; push_cast; omega)
  · obtain ⟨j, hj1, hjk, x, hx, rfl⟩ := mem_segsM hm
    have hc : x.1 ∈ segC .middle := List.mem_map_of_mem hx
    have hg := (seg_geom .middle).2.1 _ hc
    have hj1' : (1 : ℤ) ≤ j := by exact_mod_cast hj1
    have hjk' : (j : ℤ) ≤ k := by exact_mod_cast hjk
    exact shift_boxP ⟨hg.1, hg.2.1⟩ (hM _ hc) (sh_snd _) (by rw [sh_fst]; omega)
      (by rw [sh_fst]; omega)
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hm
    have hc : x.1 ∈ headC := by
      simp only [headC, List.map_append, List.mem_append]
      exact Or.inl (List.mem_map_of_mem hx)
    have hg := head_geom.2.1 _ hc
    have hk : (0 : ℤ) ≤ k := by positivity
    exact shift_boxP ⟨hg.1, hg.2.1⟩ (hH _ hc) (sh_snd _) (by rw [sh_fst]; omega)
      (by rw [sh_fst]; omega)

end Bterm

theorem travelRoute_box (word : Tile.Construction.Passes.Out.OutgoingSource.WordVersion)
    (p : Tile.Construction.Passes.Delay.Control.Parity)
        (mode : Tile.Construction.Travel.TrvKey.Mode)
    (key : Tile.Construction.Travel.TrvKey.Key)
    (live : Tile.Construction.Travel.TrvControl.finalKey
      (Tile.Construction.Passes.Out.OutgoingSource.Engine.finalState (.travel mode) word.bits) =
          some (.live key))
    (hL : 1 ≤ word.bits.length)
    (j : Fin 4) {m} (hm : m ∈ (SourcePiece.travelRoute word p mode key live).moves j) :
    StdBox word.bits.length (ptOf m.1) := by
  simp only [SourcePiece.moves] at hm
  obtain ⟨m', hm', rfl⟩ := List.mem_map.mp hm
  simp only [Tile.Construction.Travel.J.trvRoute, Tile.Construction.Travel.J.outRouteRL,
      List.map_cons, List.mem_cons,
    List.map_map] at hm'
  rcases hm' with rfl | hm'
  · show StdBox _ (ptOf (Tile.Construction.Passes.Out.BtermLiftJ.P
      (Tile.Construction.Passes.Out.BtermLiftJ.headCell _)))
    rw [ptOf_P]
    simp only [StdBox, InBox, Tile.Construction.Passes.Out.BtermLiftJ.headCell,
        Tile.Construction.Passes.Out.BtermLiftJ.sh, Prod.mk_add_mk]
    omega
  · obtain ⟨m0, hm0, rfl⟩ := List.mem_map.mp hm'
    have h := bodyM_box _ hm0
    show StdBox _ (ptOf m0.1)
    simp only [StdBox, InBox] at h ⊢
    omega

section Tdn

open Tile.Construction.Passes.Tdn.RouteJ

end Tdn

end Tile.Construction.Transport.PieceBoxRoutes



end

end

-- source: Tile.Construction.Transport.PieceBoxStations
section

set_option autoImplicit false

noncomputable section

namespace Tile.Construction.Transport.PieceBoxStations

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.Cube (InBox ptOf_translate)

open Tile.Construction.Passes.Out.OutgoingFrames (ptOf)

open Tile.Construction.Transport.PieceBoxRoutes (StdBox)

open Tile.Construction.Passes.Out.OutgoingSource (SourcePiece)

section Shear

open Tile.Construction.Passes.Lift.Lft1Shear

end Shear

/-- The cells of the eight local stations (`Tile.Construction.Passes.Lift.Lift1J.stationPieceL`). -/
theorem stationL_box (p : Parity) (b w : Bool) :
    ∀ q ∈ (Tile.Construction.Passes.Lift.Lift1J.stationPieceL p b w).map Prod.fst,
      -1 ≤ q 0 ∧ q 0 ≤ 31 ∧ -1 ≤ q 1 ∧ q 1 ≤ 25 ∧ -1 ≤ q 2 ∧ q 2 ≤ 11 := by
  cases p <;> cases b <;> cases w <;> decide +kernel

theorem travel_station_cell (p : Parity) (s : Tile.Construction.Travel.TrvControl.State)
    (b : Bool) {m : SMove} (hm : m ∈ Tile.Construction.Travel.TrvStation.stationPiece p s b) :
    -1 ≤ m.1 0 ∧ m.1 0 ≤ 31 ∧ -1 ≤ m.1 1 ∧ m.1 1 ≤ 25 ∧ -1 ≤ m.1 2 ∧ m.1 2 ≤ 11 := by
  rw [Tile.Construction.Travel.J.stationPiece_eqT] at hm
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hm
  exact stationL_box p b _ x.1 (List.mem_map_of_mem hx)

section Route

open Tile.Construction.Passes.Lift.Lft1Route

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

end Route

section Lift1

open Tile.Construction.Passes.Lift.Lft1Shear

end Lift1

section Copy

open Tile.Construction.Passes.Lift.CopyFamily

end Copy

theorem travelStation_box (word : Tile.Construction.Passes.Out.OutgoingSource.WordVersion)
    (p : Parity)
    (mode : Tile.Construction.Travel.TrvKey.Mode) (c : Fin word.bits.length)
    (j : Fin 4) {m} (hm : m ∈ (SourcePiece.travelStation word p mode c).moves j) :
    StdBox word.bits.length (ptOf m.1) := by
  simp only [SourcePiece.moves, Tile.Construction.Passes.Out.OutgoingSource.shiftMoves,
      List.map_map] at hm
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hm
  have h := travel_station_cell p _ _ hx
  have hc := c.isLt
  show StdBox _ (ptOf (Position.translate _ x.1))
  rw [ptOf_translate, Tile.Construction.Dispatch.Cube.columnOrigin_coords _ _ hc]
  simp only [StdBox, InBox, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons]
  omega

end Tile.Construction.Transport.PieceBoxStations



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

theorem phi_dly {n : ℕ} {bay : Fin 3} {idx j : ℕ} (hseg : segAt bay idx = .dly j) (i : ℕ) :
    phi n bay idx i = phiBase n bay idx := by
  simp [phi, hseg, passFlips]

theorem phi_tdm {n : ℕ} {bay : Fin 3} {idx j : ℕ} (hseg : segAt bay idx = .tdm j) (i : ℕ) :
    phi n bay idx i = phiBase n bay idx + i := by
  simp [phi, hseg, passFlips]

theorem phi_tdn {n : ℕ} {bay : Fin 3} {idx : ℕ} (hseg : segAt bay idx = .tdn) (i : ℕ) :
    phi n bay idx i = phiBase n bay idx + i := by
  simp [phi, hseg, passFlips]

end Handoff

theorem two_le_L (n : ℕ) : 2 ≤ Tile.Construction.Model.Scale.wordLengthR5 n :=
    Tile.Construction.Model.PayloadScale.two_le_wordLengthR5 n

end Tile.Construction.Passes.Out.OutgoingEnvelope



end

end

-- source: Tile.Construction.Passes.Lift.CopyConsistent
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.CopyConsistent

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Passes.Lift.Lift1J (Parity Pt Ent ents P3 parentC)

open Tile.Construction.Passes.Out.BtermLiftJ (P)

open Tile.Construction.Chain.LiftOutBox (sx stations liftSt liftPass)

open Tile.Construction.Passes.Lift.PaintLiftGeom (tabOdd cellOf)

open Tile.Construction.Passes.Out.OutgoingSource (SourcePiece WordVersion NativeFrame)

noncomputable section

theorem P3_P (c : Pt) : P3 (P c) = c := rfl

/-- Generated station cells are exactly the checked annotated shape cells. -/
theorem station_template (p : Parity) (b w : Bool) :
    liftSt (tabOdd p) b w = (ents p b w).map Ent.c := by
  have h := congrArg (List.map cellOf) (Tile.Construction.Passes.Lift.Lift1J.ents_map p b w)
  rw [Tile.Construction.Passes.Lift.PaintLiftGeom.station_cells] at h
  simpa only [List.map_map,Function.comp_def,cellOf,P3_P] using h.symm

end

end Tile.Construction.Passes.Lift.CopyConsistent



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

theorem adv_out {piece : SourcePiece} (hA : At n ρ bay s idx i piece.context frame)
    (hseg : segAt bay idx = .out) (h : piece.handoff frame = some (.outgoing ctx' frame')) :
    ∃ idx' i', Adv idx i idx' i' ∧ At n ρ bay s idx' i' ctx' frame' := by
  have hi : i = 0 := by
    have hcl := hA.2.2.2.2; rw [hseg] at hcl; exact hcl.1
  obtain ⟨h0, -, -⟩ := Tile.Construction.Passes.Out.OutgoingLegs.out_leg n bay hA.1 hseg
  exact ⟨1, 0, Or.inr ⟨by omega, rfl⟩, handoff_out hA hseg h⟩

theorem adv_lift (W3o : Lift1Output) (W3k : Lift1Key)
    (hcb : ρ.content.cb = Tile.Construction.Seed.MacroSeedWord.seedCB n) {piece : SourcePiece}
    (hA : At n ρ bay s idx i piece.context frame)
    (hseg : segAt bay idx = .lift) (h : piece.handoff frame = some (.outgoing ctx' frame')) :
    ∃ idx' i', Adv idx i idx' i' ∧ At n ρ bay s idx' i' ctx' frame' := by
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
      refine ⟨1, 1, Or.inl ⟨rfl, rfl⟩, hidx, hsend, ?_, ?_, ?_⟩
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
      refine ⟨1, 2, Or.inl ⟨rfl, rfl⟩, hidx, hsend, ?_, ?_, ?_⟩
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
      refine ⟨2, 0, Or.inr ⟨rfl, rfl⟩, by have := Tile.Construction.Passes.Out.OutgoingLegs.len_ge
                                              bay; omega, hsend, ?_, ?_, ?_⟩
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

theorem adv_trv (hcb : ρ.content.cb = Tile.Construction.Seed.MacroSeedWord.seedCB n)
    {piece : SourcePiece} {j : ℕ}
    (hA : At n ρ bay s idx i piece.context frame)
    (hseg : segAt bay idx = .trv j) (h : piece.handoff frame = some (.outgoing ctx' frame')) :
    ∃ idx' i', Adv idx i idx' i' ∧ At n ρ bay s idx' i' ctx' frame' := by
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
        refine ⟨idx, i + 1, Or.inl ⟨rfl, rfl⟩, hidx, hsend, hlen', ?_, ?_⟩
        · rw [phi_trv hseg]; show p'.flip.toBool = _; rw [toBool_flip']; exact bit_flip hbit
        · rw [hseg]
          refine ⟨by rw [hfr]; exact fr_succ n ρ bay s idx i hdz, by omega, ⟨p'.flip, ?_⟩, ho⟩
          simp only [modeAt, RunKind.travel.injEq, true_and]
          rw [if_pos (by omega)]
      · simp only [travelReceiver, Tile.Construction.Travel.TrvKey.receiver,
          HandoffTarget.outgoing.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        refine ⟨idx, i + 1, Or.inl ⟨rfl, rfl⟩, hidx, hsend, hlen', ?_, ?_⟩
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
          refine ⟨idx + 1, 0, Or.inr ⟨rfl, rfl⟩, hidx1, hsend, hlen', hflip _ rfl, ?_⟩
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
          refine ⟨idx + 1, 0, Or.inr ⟨rfl, rfl⟩, hidx1, hsend, ?_, hflip _ rfl, ?_⟩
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
          refine ⟨idx + 1, 0, Or.inr ⟨rfl, rfl⟩, hidx1, hsend, hlen', hflip _ rfl, ?_⟩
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
        refine ⟨idx + 1, 0, Or.inr ⟨rfl, rfl⟩, hidx1, hsend, hlen', hflip _ rfl, ?_⟩
        rw [hsegn]
        exact ⟨hfr', hoff, p'.flip.toBool, rfl, ho⟩
  all_goals first
    | (simp [SourcePiece.context] at hkind; done)
    | (simp [SourcePiece.handoff] at h; done)

theorem adv_dly {piece : SourcePiece} {j : ℕ}
    (hA : At n ρ bay s idx i piece.context frame)
    (hseg : segAt bay idx = .dly j) (h : piece.handoff frame = some (.outgoing ctx' frame')) :
    ∃ idx' i', Adv idx i idx' i' ∧ At n ρ bay s idx' i' ctx' frame' := by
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
    refine ⟨idx, i + 1, Or.inl ⟨rfl, rfl⟩, hidx, hsend, ?_, ?_, ?_⟩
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
    refine ⟨idx, i + 1, Or.inl ⟨rfl, rfl⟩, hidx, hsend, ?_, ?_, ?_⟩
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
      refine ⟨idx + 1, 0, Or.inr ⟨rfl, rfl⟩, hidx1, hsend, ?_, ?_, ?_⟩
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

theorem adv_tdm {piece : SourcePiece} {j : ℕ}
    (hA : At n ρ bay s idx i piece.context frame)
    (hseg : segAt bay idx = .tdm j) (h : piece.handoff frame = some (.outgoing ctx' frame')) :
    ∃ idx' i', Adv idx i idx' i' ∧ At n ρ bay s idx' i' ctx' frame' := by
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
      refine ⟨idx, i + 1, Or.inl ⟨rfl, rfl⟩, hidx, hsend, ?_, ?_, ?_⟩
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
      refine ⟨idx + 1, 0, Or.inr ⟨rfl, rfl⟩, hidx1, hsend, ?_, ?_, ?_⟩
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

theorem adv_tdn {piece : SourcePiece}
    (hA : At n ρ bay s idx i piece.context frame)
    (hseg : segAt bay idx = .tdn) (h : piece.handoff frame = some (.outgoing ctx' frame')) :
    ∃ idx' i', Adv idx i idx' i' ∧ At n ρ bay s idx' i' ctx' frame' := by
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
      refine ⟨idx, i + 1, Or.inl ⟨rfl, rfl⟩, hidx, hsend, ?_, ?_, ?_⟩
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

/-- **Every outgoing handoff advances the index and keeps `At`.** -/
theorem adv_at {n : ℕ} {ρ : Root} {bay : Fin 3}
    {s idx i : ℕ} {frame frame' : NativeFrame} {ctx' : RunContext}
    (hcb : ρ.content.cb = Tile.Construction.Seed.MacroSeedWord.seedCB n) {piece : SourcePiece}
    (hA : At n ρ bay s idx i piece.context frame)
    (h : piece.handoff frame = some (.outgoing ctx' frame')) :
    ∃ idx' i', Adv idx i idx' i' ∧ At n ρ bay s idx' i' ctx' frame' := by
  cases hseg : segAt bay idx with
  | out => exact adv_out hA hseg h
  | lift => exact adv_lift lift1Output lift1Key hcb hA hseg h
  | trv j => exact adv_trv hcb hA hseg h
  | dly j => exact adv_dly hA hseg h
  | tdm j => exact adv_tdm hA hseg h
  | tdn => exact adv_tdn hA hseg h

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

/-- TRAVEL: the route key of an `At` pass is live (W4). -/
theorem trv_live (hcb : ρ.content.cb = Tile.Construction.Seed.MacroSeedWord.seedCB n) {j : ℕ}
    (hidx : idx < len bay)
    (hseg : segAt bay idx = .trv j) (hiV : i ≤ stageVal n (chainId bay) j) :
    ∃ key, Tile.Construction.Travel.TrvControl.finalKey (Engine.finalState
      (.travel (modeAt (stageVal n (chainId bay) j) i)) (wTrv n ρ bay j i)) = some (.live key) := by
  obtain ⟨hj, -, -⟩ := Tile.Construction.Passes.Out.OutgoingLegs.trv_leg n bay hidx hseg
  have hcb' : (cK ρ bay).cb = Tile.Construction.Seed.MacroSeedWord.seedCB n := by rw [cK_cb, hcb]
  rcases Nat.lt_or_ge i (stageVal n (chainId bay) j) with hq | hq
  · exact ⟨_, (Tile.Construction.Travel.Word.travel_step (cK ρ bay) (mk0 ρ bay) n (chainId bay) j i
      hj hq).2⟩
  · obtain rfl : i = stageVal n (chainId bay) j := le_antisymm hiV hq
    obtain ⟨-, hnext⟩ := Tile.Construction.Passes.Out.OutgoingLegs.next_trv n bay hidx hseg
    rcases hnext with ⟨hj1, hpk⟩ | ⟨hjl, -, pk, hpk, htdn, -⟩
    · rcases hpk with ⟨hpk, -⟩ | ⟨hpk, -⟩ | ⟨hpk, -⟩ <;>
        exact ⟨_, (Tile.Construction.Travel.Word.travel_exit (cK ρ bay) (mk0 ρ bay) n (chainId bay)
            j hj1 _
          hpk rfl).2⟩
    · exact ⟨_, (Tile.Construction.Travel.Word.travel_last (cK ρ bay) (mk0 ρ bay) n (chainId bay) j
        hcb' hjl pk
        hpk htdn).2⟩

/-- DELAY: the last piece of a bounded generation hands off to an outgoing context. -/
theorem delayEnd_last (run : DelayRun) (hstop : Tile.Construction.Passes.Delay.Generation.Stoppable
    run.original.bits)
    (hG : run.generation ≤ Tile.Construction.Passes.Delay.Generation.lastGeneration
        run.original.bits) (f : NativeFrame) :
    ∃ P, (delayEnd run).getLast? = some P ∧ ∃ ctx' f', P.handoff f = some (.outgoing ctx' f') := by
  have hkey := Tile.Construction.Passes.Delay.Generation.run_key_eq run
  rcases Nat.lt_or_eq_of_le hG with hlt | heq
  · obtain ⟨ph, hk | ⟨b, f0, hk⟩⟩ :=
      (Tile.Construction.Passes.Delay.Word.stage_stop _ hstop.1 hstop.2).1 _ hlt
    · rw [← hkey] at hk
      unfold delayEnd
      split
      next ph' h' => exact ⟨_, rfl, _, _, rfl⟩
      next ph' b' f' fin h' => rw [hk] at h'; cases h'
      next h' => rw [hk] at h'; cases h'
    · rw [← hkey] at hk
      have hc : Tile.Construction.Passes.Delay.West.continuing run.key = true := by rw [hk]; rfl
      unfold delayEnd
      split
      next ph' h' => rw [hk] at h'; cases h'
      next ph' b' f' fin h' =>
        rw [dif_pos hc]
        exact ⟨_, rfl, _, _, rfl⟩
      next h' => rw [hk] at h'; cases h'
  · have hk := Tile.Construction.Passes.Delay.Generation.key_last run hstop heq
    have hc : ¬ Tile.Construction.Passes.Delay.West.continuing run.key = true := by
      rw [hk]; simp [Tile.Construction.Passes.Delay.West.continuing]
    unfold delayEnd
    split
    next ph' h' => rw [hk] at h'; cases h'
    next ph' b' f' fin h' =>
      rw [dif_neg hc]
      refine ⟨.delayNew run ⟨ph', b', f', fin, h'⟩, rfl, ?_⟩
      simp only [SourcePiece.handoff]
      split
      next => exact ⟨_, _, rfl⟩
      next hne => exact (hne _ _ _ hk).elim
    next h' => rw [hk] at h'; cases h'

theorem travelReceiver_outgoing (w : WordVersion) (p :
    Tile.Construction.Passes.Delay.Control.Parity)
    (key : Tile.Construction.Travel.TrvKey.Key) (frame : NativeFrame) :
    ∃ ctx' f', travelReceiver w p key frame = .outgoing ctx' f' := by
  unfold travelReceiver
  split <;> exact ⟨_, _, rfl⟩

/-- **The last piece of an `At` pass**: its handoff is outgoing, or it is `tdnRoute 11`. -/
theorem pass_last (hcb : ρ.content.cb = Tile.Construction.Seed.MacroSeedWord.seedCB n)
    {ctx : RunContext}
    (hA : At n ρ bay s idx i ctx f) (hout : segAt bay idx = .out → OutLive ctx) :
    ∃ P, (passPieces ctx).getLast? = some P ∧
      ((∃ ctx' f', P.handoff f = some (.outgoing ctx' f')) ∨
        (segAt bay idx = .tdn ∧ tdnOff bay + i = 11 ∧
          ∃ w p, P = .tdnRoute w ⟨11, by omega⟩ p)) := by
  have hA' := hA
  obtain ⟨hidx, -, hlen, -, hcl⟩ := hA
  obtain ⟨w, k⟩ := ctx
  cases hseg : segAt bay idx with
  | out =>
      have hex := hout hseg
      rw [hseg] at hcl
      obtain ⟨-, -, hkind, -⟩ := hcl
      simp only at hkind
      subst hkind
      have hex' := hex _ _ rfl
      refine ⟨.bterm w ρ.side (!ρ.fanParity) (Classical.choice hex'), ?_, Or.inl ⟨_, _, rfl⟩⟩
      simp only [passPieces, outPieces, dif_pos hex', List.getLast?_append, List.getLast?_cons_cons,
        List.getLast?_singleton, Option.some_or]
  | lift =>
      rw [hseg] at hcl
      obtain ⟨-, hcases⟩ := hcl
      rcases hcases with ⟨rfl, ⟨p, hkind⟩, hbits⟩ | ⟨rfl, ⟨p, hkind⟩, hbits⟩ |
          ⟨rfl, ⟨p, hkind⟩, hbits⟩ <;> simp only at hkind hbits <;> subst hkind
      · have hk := lift1Key (cK ρ bay) (mk0 ρ bay) (framed_cK ρ bay) rfl (dig3 ρ bay)
        have hex : ∃ key, Tile.Construction.Passes.Lift.Lft1Shear.finalRouteKey
            (Engine.finalState .lift1 w.bits) = some key := by
          rw [hbits]; exact ⟨_, hk⟩
        refine ⟨.lift1 w p hex.choose hex.choose_spec, ?_, Or.inl ⟨_, _, rfl⟩⟩
        simp only [passPieces, liftPieces, dif_pos hex, List.getLast?_singleton]
      · exact ⟨.copy w p 0 false, rfl, Or.inl ⟨_, _, rfl⟩⟩
      · exact ⟨.copy w p 1 false, rfl, Or.inl ⟨_, _, rfl⟩⟩
  | trv j =>
      rw [hseg] at hcl
      obtain ⟨-, hiV, ⟨p, hkind⟩, hbits⟩ := hcl
      simp only at hkind hbits
      subst hkind
      have hlive : ∃ key, Tile.Construction.Travel.TrvControl.finalKey (Engine.finalState
          (.travel (modeAt (stageVal n (chainId bay) j) i)) w.bits) = some (.live key) := by
        rw [hbits]; exact trv_live hcb hidx hseg hiV
      refine ⟨.travelRoute w p _ hlive.choose hlive.choose_spec, ?_, Or.inl ?_⟩
      · simp only [passPieces, travelPieces, dif_pos hlive, List.getLast?_append,
          List.getLast?_singleton, Option.some_or]
      · obtain ⟨c', f'', hr⟩ := travelReceiver_outgoing
          (w.write (SourcePiece.travelRoute w p _ hlive.choose hlive.choose_spec).output) p
          hlive.choose (f.shift (Tile.Checker.TreeStock.pos 0 17 0))
        exact ⟨c', f'', by show some (travelReceiver _ _ _ _) = _; rw [hr]⟩
  | dly j =>
      rw [hseg] at hcl
      obtain ⟨run, hctx, -, -, -, -, hw, hG⟩ := hcl
      simp only [RunContext.mk.injEq] at hctx
      obtain ⟨rfl, rfl⟩ := hctx
      have hstop : Tile.Construction.Passes.Delay.Generation.Stoppable run.original.bits := by
        rw [hw]; exact stoppable_of_render _ _
      obtain ⟨P, hP, hh⟩ := delayEnd_last run hstop hG f
      refine ⟨P, ?_, Or.inl hh⟩
      simp only [passPieces, delayPieces, List.getLast?_append, hP, Option.some_or]
  | tdm j =>
      rw [hseg] at hcl
      obtain ⟨-, h3, p, hkind, -⟩ := hcl
      simp only at hkind
      subst hkind
      refine ⟨.tdmRoute w ⟨i, h3⟩ false p, ?_, Or.inl ?_⟩
      · simp only [passPieces, List.getLast?_append, List.getLast?_singleton, Option.some_or]
      · simp only [SourcePiece.handoff]
        split <;> exact ⟨_, _, rfl⟩
  | tdn =>
      rw [hseg] at hcl
      obtain ⟨-, hoff, p, hkind, -⟩ := hcl
      simp only at hkind
      subst hkind
      refine ⟨.tdnRoute w ⟨tdnOff bay + i, hoff⟩ p, ?_, ?_⟩
      · simp only [passPieces, List.getLast?_append, List.getLast?_singleton, Option.some_or]
      · by_cases h11 : tdnOff bay + i < 11
        · left
          simp only [SourcePiece.handoff]
          rw [dif_pos h11]
          exact ⟨_, _, rfl⟩
        · right
          refine ⟨rfl, by omega, w, p, ?_⟩
          have : (⟨tdnOff bay + i, hoff⟩ : Fin 12) = ⟨11, by omega⟩ := Fin.ext (by simp only; omega)
          rw [this]

end Pass

section Root

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

end Root

end Tile.Construction.Arm.Passes



end

end

-- source: Tile.Construction.Travel.Consistent
section

set_option autoImplicit false

namespace Tile.Construction.Travel.Consistent

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Passes.Lift.Lift1J (Parity Pt Ent P3 parentC)

open Tile.Construction.Passes.Out.BtermLiftJ (P)

open Tile.Construction.Chain.LiftOutBox (sx)

open Tile.Construction.Passes.Out.OutgoingSource (SourcePiece WordVersion NativeFrame Engine)

noncomputable section

/-- Every source TRAVEL station retains exactly the annotated native cells. -/
theorem native_station_positions (p : Parity) (s : Tile.Construction.Travel.TrvControl.State)
    (b : Bool) :
    (Tile.Construction.Travel.TrvStation.stationPiece p s b).map Prod.fst =
    (Tile.Construction.Travel.J.entsT p b (Tile.Construction.Travel.TrvControl.written s b)).map
        (fun en => P en.c) := by
  rw [Tile.Construction.Travel.J.stationPiece_eqT,←Tile.Construction.Travel.J.entsT_map]
  simp only [List.map_map,Function.comp_def,Tile.Construction.Passes.Lift.Lift1J.relabelMove]

/-- The actual source station uses the positive column index, its actual prefix
control state and its actual read bit. -/
theorem station_positions (w : WordVersion) (p : Parity)
    (mode : Tile.Construction.Travel.TrvKey.Mode)
    (c : Fin w.bits.length) (turn : Fin 4) :
    ((SourcePiece.travelStation w p mode c).moves turn).map Prod.fst =
    (Tile.Construction.Travel.J.entsT p (w.bits[c.val])
      (Tile.Construction.Travel.TrvControl.written (Engine.stateAt (.travel mode) w.bits c.val)
        (w.bits[c.val]))).map (fun en => P (sx (32*(c.val : Int)) en.c)) := by
  simp only [SourcePiece.moves,Tile.Construction.Passes.Out.OutgoingSource.shiftMoves,List.map_map,
      Function.comp_def]
  change (Tile.Construction.Travel.TrvStation.stationPiece p
      (Engine.stateAt (.travel mode) w.bits c.val) (w.bits[c.val])).map
      (fun m => Position.translate (Tile.Construction.Passes.Out.OutgoingSource.columnOrigin
          w.bits.length c.val) m.1) = _
  have h := congrArg (List.map (Position.translate
    (Tile.Construction.Passes.Out.OutgoingSource.columnOrigin w.bits.length c.val)))
    (native_station_positions p (Engine.stateAt (.travel mode) w.bits c.val) (w.bits[c.val]))
  simp only [List.map_map,Function.comp_def] at h
  rw [h]
  apply List.map_congr_left
  intro en hen
  rw [Tile.Construction.Dispatch.Cube.columnOrigin_coords _ _ c.isLt]
  funext q
  fin_cases q <;> simp [P,sx,Position.translate,add_comm]

open Tile.Checker.FiniteSingletonTrace (PhysicalMove)

open Tile.Construction.Passes.Out.BtermLiftJ (sh tailC segC headC cellsM mem_segsC)

open Tile.Construction.Passes.Lift.Lift1RouteJ (cT cS cH sh32 cellsR)

/-- Exact positions of the actually emitted return, retaining its reset
head and its original body and excluding the reference successor LU. -/
theorem route_positions (w : WordVersion) (p : Parity) (mode : Tile.Construction.Travel.TrvKey.Mode)
    (key : Tile.Construction.Travel.TrvKey.Key)
    (live : Tile.Construction.Travel.TrvControl.finalKey
        (Engine.finalState (.travel mode) w.bits)=some (.live key))
    (turn : Fin 4) :
    ((SourcePiece.travelRoute w p mode key live).moves turn).map Prod.fst =
      P (Tile.Construction.Passes.Out.BtermLiftJ.headCell (w.bits.length-1)) ::
        (Tile.Construction.Passes.Out.BtermLiftJ.bodyM (w.bits.length-1)).map Prod.fst := by
  simp only [SourcePiece.moves,Tile.Construction.Travel.J.trvRoute,
      Tile.Construction.Travel.J.outRouteRL,
    List.map_map,List.map_cons,Function.comp_def,Tile.Construction.Passes.Lift.Lift1J.relabelMove]

end

end Tile.Construction.Travel.Consistent



end

-- source: Tile.Construction.Passes.Lift.CopyHandoffSeams
section

set_option autoImplicit false

noncomputable section

namespace Tile.Construction.Passes.Lift.CopyHandoffSeams

open Tile.ATAM Tile.Geometry

open Tile.Checker.TreeStock (pos zp zm)

open Tile.Checker.FiniteSingletonTrace (PhysicalMove PhysicalTile)

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame StringMove SourcePiece WordVersion plainTile)

open Tile.Construction.Intake.DeliveryMoves (placed)

open Tile.Construction.Intake.DeliveryLinks (Move SLink)

open Tile.Construction.Passes.Fup.Links (Seam)

/-- The original scheduled LIFT branch already has a final route key.
The existing actual pass-last producer rules out its empty-key branch. -/
theorem lift1_key_of_at {n : Nat} {root : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Root}
    {bay : Fin 3} {s idx i : Nat} (w : WordVersion)
    (p : Tile.Construction.Passes.Delay.Control.Parity) (f : NativeFrame)
    (hcb : root.content.cb=Tile.Construction.Seed.MacroSeedWord.seedCB n)
    (hA : Tile.Construction.Passes.Out.OutgoingEnvelope.At n root bay s idx i ⟨w,.lift1 p⟩ f) :
    ∃ key, Tile.Construction.Passes.Lift.Lft1Shear.finalRouteKey
      (Tile.Construction.Passes.Out.OutgoingSource.Engine.finalState .lift1 w.bits)=some key := by
  classical
  have hout : Tile.Construction.Passes.Out.OutgoingLegs.segAt bay idx=.out →
      Tile.Construction.Arm.Passes.OutLive ⟨w,.lift1 p⟩ := by
    intro hseg side odd hk
    cases hk
  obtain ⟨P,hP,-⟩ := Tile.Construction.Arm.Passes.pass_last hcb hA hout
  by_contra he
  have hp : Tile.Construction.Arm.Passes.liftPieces w p=[] := by
    simp only [Tile.Construction.Arm.Passes.liftPieces,dif_neg he]
  simp only [Tile.Construction.Arm.Passes.passPieces,hp,List.getLast?_nil] at hP
  cases hP

end Tile.Construction.Passes.Lift.CopyHandoffSeams

end



end

-- source: Tile.Construction.Passes.Out.LiftConsistent
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Out.LiftConsistent

open Tile.ATAM Tile.Geometry

open Tile.Checker.TreeStock (pos)

open Tile.Construction.Passes.Lift.CopyConsistent

end Tile.Construction.Passes.Out.LiftConsistent

namespace Tile.Construction.Passes.Out.LiftConsistent.LiftRoute

open Tile.ATAM Tile.Geometry

open Tile.Checker.TreeStock (pos)

open Tile.Construction.Passes.Lift.CopyConsistent

open Tile.ATAM Tile.Geometry

open Tile.Checker.TreeStock (pos)

open Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Chain.LiftOutBox

theorem place_inj (f : NativeFrame) :
    Function.Injective f.place := by
  intro a b h
  apply QuarterTurn.rotatePosition_injective
    (Tile.Construction.Native.QT.rhoPow f.turn.val)
  exact add_left_cancel h

theorem nextWord_length (w : WordVersion) (side : Fin 4)
    (odd : Bool) (ex : OutExit w side odd) :
    (nextWord w side odd ex).bits.length = w.bits.length := by
  have hl := Tile.Construction.Select.Tail.output_length (Tile.Construction.Arm.Passes.toCbp ex)
  simpa [nextWord,WordVersion.write,SourcePiece.output,
    Tile.Construction.Arm.Passes.toCbp,
        Tile.Construction.Passes.Out.OutgoingSource.Dispatch.CbpExit.output]
    using hl

end Tile.Construction.Passes.Out.LiftConsistent.LiftRoute

namespace Tile.Construction.Passes.Out.LiftConsistent

open Tile.ATAM Tile.Geometry

open Tile.Checker.TreeStock (pos)

open Tile.Construction.Passes.Lift.CopyConsistent

open Tile.Construction.Passes.Out.OutgoingSource (WordVersion OutExit NativeFrame SourcePiece StringMove plainTile)

/-- Original scheduled OUT supplies its own selected exit and actual
next LIFT key. The complete OUT station prefix is disjoint from the whole
actual next pass, with original full moves and frames. -/
theorem out_stations_next_lift_at
    {n : Nat} {root : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Root} {bay : Fin 3}
        {s idx i : Nat}
    (w : WordVersion) (side : Fin 4) (odd : Bool) (f : NativeFrame)
    (hcb : root.content.cb=Tile.Construction.Seed.MacroSeedWord.seedCB n)
    (hA : Tile.Construction.Passes.Out.OutgoingEnvelope.At n root bay s idx i ⟨w,.out side odd⟩ f)
    (ctx' : Tile.Construction.Passes.Out.OutgoingSource.RunContext) (f' : NativeFrame)
    (hnext : Tile.Construction.Arm.Passes.passNext ⟨w,.out side odd⟩ f=some (.outgoing ctx' f')) :
    ∃ ex : OutExit w side odd,
      ctx'=⟨LiftRoute.nextWord w side odd ex,.lift1
          (Tile.Construction.Passes.Delay.Control.Parity.ofBool (!odd))⟩ ∧
      f'=f.shift (pos 0 17 0) ∧
      ((Tile.Construction.Arm.Passes.passPieces ⟨w,.out side odd⟩).flatMap fun P =>
        Tile.Construction.Intake.DeliveryMoves.placed f (P.moves f.turn)) =
        ((List.finRange w.bits.length).flatMap fun c =>
          Tile.Construction.Intake.DeliveryMoves.placed f ((SourcePiece.outStation w side odd c
            (Tile.Construction.Arm.Passes.outTrace ex c)).moves f.turn)) ++
        Tile.Construction.Intake.DeliveryMoves.placed f ((SourcePiece.outExtra w side odd ex).moves
            f.turn) ++
        Tile.Construction.Intake.DeliveryMoves.placed f ((SourcePiece.bterm w side odd ex).moves
            f.turn) ∧
      List.Disjoint
        (((List.finRange w.bits.length).flatMap fun c =>
          Tile.Construction.Intake.DeliveryMoves.placed f ((SourcePiece.outStation w side odd c
            (Tile.Construction.Arm.Passes.outTrace ex c)).moves f.turn)).map Prod.fst)
        (((Tile.Construction.Arm.Passes.passPieces ctx').flatMap fun P =>
          Tile.Construction.Intake.DeliveryMoves.placed f' (P.moves f'.turn)).map Prod.fst) := by
  classical
  by_cases he : Nonempty (OutExit w side odd)
  · let ex := Classical.choice he
    have hl : (Tile.Construction.Arm.Passes.passPieces ⟨w,.out side odd⟩).getLast?=
        some (SourcePiece.bterm w side odd ex) := by
      simp only [Tile.Construction.Arm.Passes.passPieces,Tile.Construction.Arm.Passes.outPieces,
          dif_pos he,
        List.getLast?_append,List.getLast?_cons_cons,List.getLast?_singleton,Option.some_or] <;> rfl
    have hhand : (SourcePiece.bterm w side odd ex).handoff f=some (.outgoing ctx' f') := by
      simpa only [Tile.Construction.Arm.Passes.passNext,hl,Option.bind_some] using hnext
    obtain ⟨idx',i',-,hA'⟩ := Tile.Construction.Arm.Passes.adv_at hcb hA hhand
    have hshape : ctx'=⟨LiftRoute.nextWord w side odd ex,
        .lift1 (Tile.Construction.Passes.Delay.Control.Parity.ofBool (!odd))⟩ ∧
            f'=f.shift (pos 0 17 0) := by
      simpa only [SourcePiece.handoff,LiftRoute.nextWord,Option.some.injEq,
        Tile.Construction.Passes.Out.OutgoingSource.HandoffTarget.outgoing.injEq] using hhand.symm
    obtain ⟨rfl,rfl⟩ := hshape
    refine ⟨ex,rfl,rfl,?_,?_⟩
    · simp only [Tile.Construction.Arm.Passes.passPieces,Tile.Construction.Arm.Passes.outPieces,
        dif_pos he,
        List.flatMap_append,List.flatMap_map,List.flatMap_cons,List.flatMap_nil,
        List.append_nil,List.append_assoc]
      rfl
    · have hex := Tile.Construction.Passes.Lift.CopyHandoffSeams.lift1_key_of_at _ _ _ hcb hA'
      let key := hex.choose
      have hp : Tile.Construction.Arm.Passes.passPieces
          ⟨LiftRoute.nextWord w side odd ex,.lift1
              (Tile.Construction.Passes.Delay.Control.Parity.ofBool (!odd))⟩ =
          [SourcePiece.lift1 (LiftRoute.nextWord w side odd ex)
            (Tile.Construction.Passes.Delay.Control.Parity.ofBool (!odd)) key hex.choose_spec] := by
        simp only [Tile.Construction.Arm.Passes.passPieces,Tile.Construction.Arm.Passes.liftPieces,
            dif_pos hex] <;> rfl
      rw [hp]
      simp only [List.flatMap_singleton]
      intro x hx hy
      rw [List.map_flatMap] at hx
      obtain ⟨c,hc,hcx⟩ := List.mem_flatMap.mp hx
      simp only [Tile.Construction.Intake.DeliveryMoves.placed,List.map_map,Function.comp_def]
          at hcx hy
      obtain ⟨a,ha,hax⟩ := List.mem_map.mp hcx
      obtain ⟨b,hb,hbx⟩ := List.mem_map.mp hy
      exact actual_outStation_nextLift_piece_ne w side odd ex c f key hex.choose_spec
        a b ha hb (hax.trans hbx.symm)
  · have hz : Tile.Construction.Arm.Passes.passNext ⟨w,.out side odd⟩ f=none := by
      simp only [Tile.Construction.Arm.Passes.passNext,Tile.Construction.Arm.Passes.passPieces,
          Tile.Construction.Arm.Passes.outPieces,
        dif_neg he,List.getLast?_nil,Option.bind_none]
    rw [hz] at hnext
    cases hnext

end Tile.Construction.Passes.Out.LiftConsistent

namespace Tile.Construction.Passes.Out.LiftConsistent.BtermRoute

open Tile.ATAM Tile.Geometry

open Tile.Checker.TreeStock (pos)

open Tile.Construction.Passes.Lift.CopyConsistent

open Tile.Construction.Passes.Out.OutgoingSource (WordVersion OutExit NativeFrame SourcePiece StringMove plainTile)

open Tile.ATAM Tile.Geometry

open Tile.Construction.Passes.Out.BtermLiftJ (P sh tailC segC headC cellsM mem_segsC)

open Tile.Construction.Passes.Lift.Lift1RouteJ (cT cS cH sh32 cellsR)

open Tile.Checker.TreeStock (pos)

end Tile.Construction.Passes.Out.LiftConsistent.BtermRoute

namespace Tile.Construction.Passes.Out.LiftConsistent

open Tile.ATAM Tile.Geometry

open Tile.Checker.TreeStock (pos)

open Tile.Construction.Passes.Lift.CopyConsistent

open Tile.Construction.Passes.Out.OutgoingSource (WordVersion OutExit NativeFrame SourcePiece StringMove plainTile)

end Tile.Construction.Passes.Out.LiftConsistent

namespace Tile.Construction.Passes.Out.LiftConsistent.BtermStations

open Tile.ATAM Tile.Geometry

open Tile.Checker.TreeStock (pos)

open Tile.Construction.Passes.Lift.CopyConsistent

open Tile.Construction.Passes.Out.OutgoingSource (WordVersion OutExit NativeFrame SourcePiece StringMove plainTile)

open Tile.Construction.Passes.Out.BtermLiftJ

theorem P3_P (c : Pt) : Tile.Construction.Passes.Lift.Lift1J.P3 (P c) = c := rfl

theorem bodyM_positions (m : Nat) :
    (bodyM m).map (fun a => Tile.Construction.Passes.Lift.Lift1J.P3 a.1) = bodyCells m := by
  have h : ((bodyM m).map Prod.fst).map Tile.Construction.Passes.Lift.Lift1J.P3 = bodyCells m := by
    simp only [bodyM,bodyCells,List.map_append,map_fst_toMove,segsM_fst,
      List.map_map,Function.comp_def,P3_P,tailC,segC]
    simp only [toMove,P3_P]
    have hid : (segsC m).map (fun x => x) = segsC m := by
      change (segsC m).map id = segsC m
      exact List.map_id _
    rw [hid]
  simpa only [List.map_map,Function.comp_def] using h

end Tile.Construction.Passes.Out.LiftConsistent.BtermStations

namespace Tile.Construction.Passes.Out.LiftConsistent

open Tile.ATAM Tile.Geometry

open Tile.Checker.TreeStock (pos)

open Tile.Construction.Passes.Lift.CopyConsistent

open Tile.Construction.Passes.Out.OutgoingSource (WordVersion OutExit NativeFrame SourcePiece StringMove plainTile)

/-- The original single OUT extra lies below the entire actual next LIFT.
The lower bound comes from the checked whole source pass cell map. -/
theorem actual_outExtra_nextLift_piece_ne
    (w : WordVersion) (side : Fin 4) (odd : Bool) (ex : OutExit w side odd)
    (f : NativeFrame) (key : Tile.Construction.Passes.Lift.Lft1Route.RouteKey)
    (live : Tile.Construction.Passes.Lift.Lft1Shear.finalRouteKey
        (Tile.Construction.Passes.Out.OutgoingSource.Engine.finalState .lift1
      (LiftRoute.nextWord w side odd ex).bits)=some key)
    (mOut mLift : StringMove)
    (hOut : mOut ∈ (SourcePiece.outExtra w side odd ex).moves f.turn)
    (hLift : mLift ∈ (SourcePiece.lift1 (LiftRoute.nextWord w side odd ex)
      (Tile.Construction.Passes.Delay.Control.Parity.ofBool (!odd)) key live).moves
      (f.shift (pos 0 17 0)).turn) :
    f.place mOut.1 ≠ (f.shift (pos 0 17 0)).place mLift.1 := by
  let v := LiftRoute.nextWord w side odd ex
  let p := Tile.Construction.Passes.Delay.Control.Parity.ofBool (!odd)
  have hlen : v.bits.length = w.bits.length := LiftRoute.nextWord_length w side odd ex
  have hw : v.bits ≠ [] := by
    intro hz
    have := ex.column.isLt
    rw [hz] at hlen
    simp only [List.length_nil] at hlen
    omega
  have hlast : w.bits.length-1 < w.bits.length := by have := ex.column.isLt; omega
  have hOutY : mOut.1 1 = 2 := by
    simp only [SourcePiece.moves,List.mem_singleton] at hOut
    rw [hOut]
    rw [Tile.Construction.Dispatch.Cube.columnOrigin_coords _ _ hlast]
    simp [Position.translate_apply,pos]
  simp only [SourcePiece.moves] at hLift
  obtain ⟨src,hsrc,hsrcEq⟩ := List.mem_map.mp hLift
  have hLiftPos : mLift.1 = src.1 := by cases hsrcEq; rfl
  have hm : Tile.Construction.Passes.Lift.PaintLiftGeom.cellOf src ∈
      Tile.Construction.Chain.LiftOutBox.liftPass
          (Tile.Construction.Passes.Lift.PaintLiftGeom.tabOdd p)
        (Tile.Construction.Passes.Lift.PaintLiftGeom.shapes p
            Tile.Construction.Passes.Lift.Lft1Control.initial v.bits) := by
    rw [← Tile.Construction.Passes.Lift.PaintLiftGeom.lift1_pass_cells p key v.bits hw]
    exact List.mem_map_of_mem hsrc
  have hsh : Tile.Construction.Passes.Lift.PaintLiftGeom.shapes p
      Tile.Construction.Passes.Lift.Lft1Control.initial v.bits ≠ [] := by
    intro hz
    have hl := Tile.Construction.Passes.Lift.PaintLiftGeom.shapes_length p v.bits
        Tile.Construction.Passes.Lift.Lft1Control.initial
    rw [hz] at hl
    have hpos := List.length_pos_of_ne_nil hw
    simp only [List.length_nil] at hl
    omega
  have ht := Tile.Construction.Chain.LiftOutBox.lift_pass_tight
      (Tile.Construction.Passes.Lift.PaintLiftGeom.tabOdd p) _ hsh _ hm
  have hLiftY : -1 ≤ mLift.1 1 := by
    rw [hLiftPos]
    exact ht.2.2.1
  intro hcollision
  have hlocal : mOut.1 = pos 0 17 0 + mLift.1 := by
    apply LiftRoute.place_inj f
    rw [← Tile.Construction.Tower.PredSeams.frame_shift_place]
    exact hcollision
  have hy := congrFun hlocal (1:Fin 3)
  simp [pos,Pi.add_apply] at hy
  omega

/-- Complete original scheduled OUT and its actual next LIFT pass have
no common position. The actual schedule supplies the exit, output word,
live key and frame; no independent geometry or liveness premise is added. -/
theorem out_lift_at_positions_disjoint
    {n : Nat} {root : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Root} {bay : Fin 3}
        {s idx i : Nat}
    (w : WordVersion) (side : Fin 4) (odd : Bool) (f : NativeFrame)
    (hcb : root.content.cb=Tile.Construction.Seed.MacroSeedWord.seedCB n)
    (hA : Tile.Construction.Passes.Out.OutgoingEnvelope.At n root bay s idx i ⟨w,.out side odd⟩ f)
    (ctx' : Tile.Construction.Passes.Out.OutgoingSource.RunContext) (f' : NativeFrame)
    (hnext : Tile.Construction.Arm.Passes.passNext ⟨w,.out side odd⟩ f=some (.outgoing ctx' f')) :
    List.Disjoint
      (((Tile.Construction.Arm.Passes.passPieces ⟨w,.out side odd⟩).flatMap fun P =>
        Tile.Construction.Intake.DeliveryMoves.placed f (P.moves f.turn)).map Prod.fst)
      (((Tile.Construction.Arm.Passes.passPieces ctx').flatMap fun P =>
        Tile.Construction.Intake.DeliveryMoves.placed f' (P.moves f'.turn)).map Prod.fst) := by
  classical
  obtain ⟨ex,rfl,rfl,hparts,hstations⟩ :=
    out_stations_next_lift_at w side odd f hcb hA ctx' f' hnext
  rw [hparts,List.map_append,List.map_append]
  simp only [List.disjoint_append_left,and_assoc]
  refine ⟨hstations,?_,?_⟩
  all_goals
    by_cases hex : ∃ key, Tile.Construction.Passes.Lift.Lft1Shear.finalRouteKey
        (Tile.Construction.Passes.Out.OutgoingSource.Engine.finalState .lift1
          (LiftRoute.nextWord w side odd ex).bits)=some key
    · let key := hex.choose
      have hp : Tile.Construction.Arm.Passes.passPieces
          ⟨LiftRoute.nextWord w side odd ex,.lift1
              (Tile.Construction.Passes.Delay.Control.Parity.ofBool (!odd))⟩ =
          [SourcePiece.lift1 (LiftRoute.nextWord w side odd ex)
            (Tile.Construction.Passes.Delay.Control.Parity.ofBool (!odd)) key hex.choose_spec] := by
        simp only [Tile.Construction.Arm.Passes.passPieces,Tile.Construction.Arm.Passes.liftPieces,
            dif_pos hex] <;> rfl
      rw [hp]
      simp only [List.flatMap_singleton]
      intro x hx hy
      simp only [Tile.Construction.Intake.DeliveryMoves.placed,List.map_map,Function.comp_def]
          at hx hy
      obtain ⟨a,ha,hax⟩ := List.mem_map.mp hx
      obtain ⟨b,hb,hbx⟩ := List.mem_map.mp hy
      first
      | exact actual_outExtra_nextLift_piece_ne w side odd ex f key hex.choose_spec
          a b ha hb (hax.trans hbx.symm)
      | exact actual_bterm_nextLift_piece_ne w side odd ex f key hex.choose_spec
          a b ha hb (hax.trans hbx.symm)
    · simp only [Tile.Construction.Arm.Passes.passPieces,Tile.Construction.Arm.Passes.liftPieces,
        dif_neg hex,
        List.flatMap_nil,List.map_nil,List.disjoint_nil_right]

end Tile.Construction.Passes.Out.LiftConsistent



end

-- source: Tile.Construction.Travel.AdjacentConsistent
section

set_option autoImplicit false

namespace Tile.Construction.Travel.AdjacentConsistent

open Tile.ATAM Tile.Geometry

open Tile.Construction.Passes.Out.OutgoingSource (WordVersion Engine SourcePiece RunContext NativeFrame bitRun)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root)

open Tile.Construction.Passes.Out.OutgoingEnvelope (At cK mk0 wTrv)

open Tile.Construction.Travel.Word (stageVal stageWord)

open Tile.Construction.Travel.RouteOK (modeAt)

open Tile.Construction.Passes.Fan.StructuralWord (chainId)

open Tile.Construction.Passes.Lift.Lift1J (Parity Ent Pt)

/-- Every output bit is the transition output at the retained input prefix. -/
theorem bitRun_output_get? {State : Type} (delta : State → Bool → Bool × State) :
    ∀ (word : List Bool) (st : State) (c : Nat),
      (bitRun delta st word).1[c]? =
        word[c]?.map (fun b => (delta (Tile.Construction.Passes.Out.OutgoingSource.controlAt delta
                                st word c) b).1) := by
  intro word
  induction word with
  | nil => intro st c; simp [bitRun]
  | cons b word ih =>
    intro st c
    cases c with
    | zero => simp [bitRun,Tile.Construction.Passes.Out.OutgoingSource.controlAt]
    | succ c =>
      simpa only
          [bitRun,List.getElem?_cons_succ,Tile.Construction.Passes.Out.OutgoingSource.controlAt,
          List.take_succ_cons] using
        ih (delta st b).2 c

/-- The read bit of the written word is exactly this station's written bit. -/
theorem travel_output_get (w : List Bool) (mode : Tile.Construction.Travel.TrvKey.Mode)
    (c : Nat) (hc : c < w.length) :
    (Engine.output (.travel mode) w)[c]'(by
        rw [Tile.Construction.Passes.Delay.Generation.output_length];exact hc) =
      Tile.Construction.Travel.TrvControl.written (Engine.stateAt (.travel mode) w c) w[c] := by
  have h := bitRun_output_get? (Engine.delta (.travel mode)) w (Engine.initial (.travel mode)) c
  change (Engine.output (.travel mode) w)[c]? =
    w[c]?.map (fun b => Tile.Construction.Travel.TrvControl.written
        (Engine.stateAt (.travel mode) w c) b) at h
  have ho : c < (Engine.output (.travel mode) w).length := by
    rw [Tile.Construction.Passes.Delay.Generation.output_length]
    exact hc
  simpa only [List.getElem?_eq_getElem hc,List.getElem?_eq_getElem ho,
    Option.map_some,Option.some.injEq] using h

theorem station_bounds_checked (p : Parity) (b w : Bool) :
    station_bounds_check p b w = true := by
  cases p <;> cases b <;> cases w <;> decide

theorem station_pair_checked (p : Parity) (b w v : Bool) :
    station_pair_check p b w v = true := by
  cases p <;> cases b <;> cases w <;> cases v <;> decide

/-- The checked source bounds apply to every actual native station entry. -/
theorem station_bounds (p : Parity) (b w : Bool) (a : Ent)
    (ha : a ∈ Tile.Construction.Travel.J.entsT p b w) :
    -1 ≤ a.c.2.1 ∧ a.c.2.1 ≤ 20 ∧ (16 ≤ a.c.2.1 → a.c.1 ≤ 5) ∧
      a.c ≠ (-1,18,0) ∧ (a.c.1 = 31 → a.c.2.1 ≤ 3 → a.c = (31,1,0)) := by
  have h := List.all_eq_true.mp (station_bounds_checked p b w) a ha
  simpa only [decide_eq_true_eq] using h

/-- At the same column the actual written/read bit coupling excludes the
only possible upper-store versus lower-reader overlap. -/
theorem station_pair_same_column_ne (p : Parity) (b w v : Bool) (a z : Ent)
    (ha : a ∈ Tile.Construction.Travel.J.entsT p b w) (hz : z ∈
        Tile.Construction.Travel.J.entsT p.flip w v)
    (haY : 16 ≤ a.c.2.1) (hzY : z.c.2.1 ≤ 3) :
    a.c ≠ (z.c.1,17+z.c.2.1,z.c.2.2) := by
  have ha' : a ∈ (Tile.Construction.Travel.J.entsT p b w).filter
      (fun a => decide (16 ≤ a.c.2.1)) := by
    simpa only [List.mem_filter,decide_eq_true_eq] using And.intro ha haY
  have hz' : z ∈ (Tile.Construction.Travel.J.entsT p.flip w v).filter
      (fun z => decide (z.c.2.1 ≤ 3)) := by
    simpa only [List.mem_filter,decide_eq_true_eq] using And.intro hz hzY
  have h := List.all_eq_true.mp
    (List.all_eq_true.mp (station_pair_checked p b w v) a ha') z hz'
  simpa only [decide_eq_true_eq] using h

/-- Original adjacent station columns are disjoint once equal column
indices imply the actual read/write bit relation. Different-column
boundary exclusion requires no relation between their read bits. -/
theorem station_pair_positions_ne (p : Parity) (b w b' v : Bool)
    (a z : Ent) (ha : a ∈ Tile.Construction.Travel.J.entsT p b w)
    (hz : z ∈ Tile.Construction.Travel.J.entsT p.flip b' v) (c d : Nat)
    (hcouple : c = d → b' = w) :
    Tile.Construction.Chain.LiftOutBox.sx (32*(c:Int)) a.c ≠
      up17 (Tile.Construction.Chain.LiftOutBox.sx (32*(d:Int)) z.c) := by
  obtain ⟨hay0,hay1,hax,hanot,-⟩ := station_bounds p b w a ha
  obtain ⟨hzy0,hzy1,-,-,hzright⟩ := station_bounds p.flip b' v z hz
  obtain ⟨haxrange,-,-⟩ := (Tile.Construction.Travel.J.allShapesT p b w).slab a ha
  obtain ⟨hzxrange,-,-⟩ := (Tile.Construction.Travel.J.allShapesT p.flip b' v).slab z hz
  intro he
  have hx := congrArg (fun q : Pt => q.1) he
  have hy := congrArg (fun q : Pt => q.2.1) he
  have hh := congrArg (fun q : Pt => q.2.2) he
  simp only [Tile.Construction.Chain.LiftOutBox.sx,up17] at hx hy hh
  have haY : 16 ≤ a.c.2.1 := by omega
  have hzY : z.c.2.1 ≤ 3 := by omega
  have hax5 := hax haY
  by_cases hcd : c = d
  · have hread := hcouple hcd
    subst d
    subst b'
    apply station_pair_same_column_ne p b w v a z ha hz haY hzY
    apply Prod.ext
    · omega
    · apply Prod.ext <;> omega
  · have hnear : c = d+1 := by omega
    have hzX : z.c.1 = 31 := by omega
    have haX : a.c.1 = -1 := by omega
    have hfork := hzright hzX hzY
    have hzY1 : z.c.2.1 = 1 := congrArg (fun q : Pt => q.2.1) hfork
    have hzZ0 : z.c.2.2 = 0 := congrArg (fun q : Pt => q.2.2) hfork
    apply hanot
    exact Prod.ext haX (Prod.ext (by change a.c.2.1 = 18; omega)
      (by change a.c.2.2 = 0; omega))

open Tile.Construction.Passes.Out.BtermLiftJ (sh tailC segC headCell headPiece segsC mem_segsC)

open Tile.Construction.Family.SelectKeyedRoute (Phase)

open Tile.Construction.Chain.LiftOutBox (sx)

/-- Source-body decomposition, using the checked arbitrary-length mem_segsC. -/
theorem route_cases (L : Nat) (hL : 2 ≤ L) (q : Pt)
    (hq : q ∈ trvCells (L - 1)) :
    q = headCell (L - 1) ∨
    (∃ t ∈ tailC, q = t + sh L) ∨
    (∃ a ∈ segC .first, q = a + sh L) ∨
    (∃ j : Nat, 1 ≤ j ∧ j < L ∧
      ∃ a ∈ segC .middle, q = a + sh j) ∨
    (∃ a ∈ headPiece.map Prod.fst, q = a + sh 0) := by
  have hsub : (L - 1) + 1 = L := by omega
  simp only [trvCells, Tile.Construction.Passes.Out.LiftConsistent.BtermStations.bodyCells,
    hsub, List.mem_cons, List.mem_append] at hq
  rcases hq with hhead | ht | hf | hm | hh
  · exact Or.inl hhead
  · obtain ⟨a, ha, he⟩ := List.mem_map.mp ht
    exact Or.inr (Or.inl ⟨a, ha, he.symm⟩)
  · obtain ⟨a, ha, he⟩ := List.mem_map.mp hf
    exact Or.inr (Or.inr (Or.inl ⟨a, ha, he.symm⟩))
  · obtain ⟨j, hj1, hjm, a, ha, rfl⟩ := mem_segsC hm
    exact Or.inr (Or.inr (Or.inr (Or.inl
      ⟨j, hj1, by omega, a, ha, rfl⟩)))
  · obtain ⟨a, ha, he⟩ := List.mem_map.mp hh
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨a, ha, he.symm⟩)))

theorem tail_y :
    ∀ a ∈ tailC, a.2.1 ≤ 8 := by decide

theorem seg_y (ph : Phase) :
    ∀ a ∈ segC ph,
      8 ≤ a.2.1 ∧ a.2.1 ≤ (if ph = .first then (18 : ℤ) else 19) := by
  cases ph <;> decide

theorem head_box :
    ∀ a ∈ headPiece.map Prod.fst,
      -2 ≤ a.1 ∧ a.1 ≤ 2 ∧ 8 ≤ a.2.1 ∧ a.2.1 ≤ 25 := by
  decide

theorem rr_head_middle_check :
    ((headPiece.map Prod.fst).all fun a =>
      (segC .middle).all fun b =>
        decide (a + sh 0 ≠ up17 (b + sh 1))) = true := by
  decide

theorem rr_head_head_check :
    ((headPiece.map Prod.fst).all fun a =>
      (headPiece.map Prod.fst).all fun b =>
        decide (a + sh 0 ≠ up17 (b + sh 0))) = true := by
  decide

theorem rr_head_middle_ne (a b : Pt)
    (ha : a ∈ headPiece.map Prod.fst)
    (hb : b ∈ segC .middle) :
    a + sh 0 ≠ up17 (b + sh 1) :=
  of_decide_eq_true
    ((List.all_eq_true.mp ((List.all_eq_true.mp
      rr_head_middle_check) a ha)) b hb)

theorem rr_head_head_ne (a b : Pt)
    (ha : a ∈ headPiece.map Prod.fst)
    (hb : b ∈ headPiece.map Prod.fst) :
    a + sh 0 ≠ up17 (b + sh 0) :=
  of_decide_eq_true
    ((List.all_eq_true.mp ((List.all_eq_true.mp
      rr_head_head_check) a ha)) b hb)

theorem rr_high_before_tail (L : Nat) (hL : 2 ≤ L)
    (q : Pt) (hq : q ∈ trvCells (L - 1))
    (hy : 19 ≤ q.2.1) :
    q.1 < 32 * (L : ℤ) - 1 := by
  rcases route_cases L hL q hq with hh | ht | hf | hm | hh
  · subst q
    simp [headCell, sh, Prod.mk_add_mk,Prod.fst_add,Prod.snd_add] at hy
  · obtain ⟨a, ha, rfl⟩ := ht
    have hya := tail_y a ha
    simp [sh, Prod.mk_add_mk,Prod.fst_add,Prod.snd_add] at hy
    omega
  · obtain ⟨a, ha, rfl⟩ := hf
    have hya : a.2.1 ≤ 18 := by simpa using (seg_y .first a ha).2
    simp [sh, Prod.mk_add_mk,Prod.fst_add,Prod.snd_add] at hy
    omega
  · obtain ⟨j, hj1, hjL, a, ha, rfl⟩ := hm
    have hxa := (Tile.Construction.Passes.Out.BtermLiftJ.seg_geom .middle).2.1 a ha
    have hj : (j : ℤ) < L := by exact_mod_cast hjL
    simp [sh, Prod.mk_add_mk,Prod.fst_add,Prod.snd_add] at *
    omega
  · obtain ⟨a, ha, rfl⟩ := hh
    have hxa := head_box a ha
    simp [sh, Prod.mk_add_mk,Prod.fst_add,Prod.snd_add]
    omega

theorem rr_top_is_head (L : Nat) (hL : 2 ≤ L)
    (q : Pt) (hq : q ∈ trvCells (L - 1))
    (hy : 25 ≤ q.2.1) :
    ∃ a ∈ headPiece.map Prod.fst, q = a + sh 0 := by
  rcases route_cases L hL q hq with hh | ht | hf | hm | hh
  · subst q
    simp [headCell, sh, Prod.mk_add_mk,Prod.fst_add,Prod.snd_add] at hy
  · obtain ⟨a, ha, rfl⟩ := ht
    have hya := tail_y a ha
    simp [sh, Prod.mk_add_mk,Prod.fst_add,Prod.snd_add] at hy
    omega
  · obtain ⟨a, ha, rfl⟩ := hf
    have hya : a.2.1 ≤ 18 := by simpa using (seg_y .first a ha).2
    simp [sh, Prod.mk_add_mk,Prod.fst_add,Prod.snd_add] at hy
    omega
  · obtain ⟨j, hj1, hjL, a, ha, rfl⟩ := hm
    have hya := (seg_y .middle a ha).2
    simp [sh, Prod.mk_add_mk,Prod.fst_add,Prod.snd_add] at hy
    omega
  · exact hh

/-- OLD emitted route / NEXT emitted route, with exactly the same width.
    The native +17 shift acts on the entire next return, including its
    head, and neither route contains its prospective LU. -/
theorem travel_RR (L : Nat) (hL : 2 ≤ L)
    (q r : Pt) (hq : q ∈ trvCells (L - 1))
    (hr : r ∈ trvCells (L - 1)) :
    q ≠ up17 r := by
  intro heq
  rcases route_cases L hL r hr with rh | rt | rf | rm | rhd
  · subst r
    have hy : 19 ≤ q.2.1 := by
      have h := congrArg (fun x : Pt => x.2.1) heq
      simp [up17, headCell, sh, Prod.mk_add_mk,Prod.fst_add,Prod.snd_add] at h
      omega
    have hx := rr_high_before_tail L hL q hq hy
    have h := congrArg (fun x : Pt => x.1) heq
    simp [up17, headCell, sh, Prod.mk_add_mk,Prod.fst_add,Prod.snd_add] at h
    omega
  · obtain ⟨b, hb, rfl⟩ := rt
    have hy : 19 ≤ q.2.1 := by
      have h := congrArg (fun x : Pt => x.2.1) heq
      have hby : 2 ≤ b.2.1 := by
        -- Original tail starts after (0,2,0), ending at the fork y=8.
        exact (show ∀ x ∈ tailC, 2 ≤ x.2.1 from by decide) b hb
      simp [up17, sh, Prod.mk_add_mk,Prod.fst_add,Prod.snd_add] at h
      omega
    have hx := rr_high_before_tail L hL q hq hy
    have hb0 : 0 ≤ b.1 := (Tile.Construction.Passes.Out.BtermLiftJ.tail_geom).2.1 b hb |>.1
    have h := congrArg (fun x : Pt => x.1) heq
    simp [up17, sh, Prod.mk_add_mk,Prod.fst_add,Prod.snd_add] at h
    omega
  · obtain ⟨b, hb, rfl⟩ := rf
    have hy : 25 ≤ q.2.1 := by
      have h := congrArg (fun x : Pt => x.2.1) heq
      have hby := (seg_y .first b hb).1
      simp [up17, sh, Prod.mk_add_mk,Prod.fst_add,Prod.snd_add] at h
      omega
    obtain ⟨a, ha, rfl⟩ := rr_top_is_head L hL q hq hy
    have hxa := (head_box a ha).2.1
    have hxb := (Tile.Construction.Passes.Out.BtermLiftJ.seg_geom .first).2.1 b hb |>.1
    have h := congrArg (fun x : Pt => x.1) heq
    simp [up17, sh, Prod.mk_add_mk,Prod.fst_add,Prod.snd_add] at h
    have hcast : (2 : ℤ) ≤ L := by exact_mod_cast hL
    omega
  · obtain ⟨j, hj1, hjL, b, hb, rfl⟩ := rm
    have hy : 25 ≤ q.2.1 := by
      have h := congrArg (fun x : Pt => x.2.1) heq
      have hby := (seg_y .middle b hb).1
      simp [up17, sh, Prod.mk_add_mk,Prod.fst_add,Prod.snd_add] at h
      omega
    obtain ⟨a, ha, rfl⟩ := rr_top_is_head L hL q hq hy
    by_cases hj : j = 1
    · subst j
      exact rr_head_middle_ne a b ha hb heq
    · have hj2 : (2 : ℤ) ≤ j := by omega
      have hxa := (head_box a ha).2.1
      have hxb := (Tile.Construction.Passes.Out.BtermLiftJ.seg_geom .middle).2.1 b hb |>.1
      have h := congrArg (fun x : Pt => x.1) heq
      simp [up17, sh, Prod.mk_add_mk,Prod.fst_add,Prod.snd_add] at h
      omega
  · obtain ⟨b, hb, rfl⟩ := rhd
    have hy : 25 ≤ q.2.1 := by
      have h := congrArg (fun x : Pt => x.2.1) heq
      have hby := (head_box b hb).2.2.1
      simp [up17, sh, Prod.mk_add_mk,Prod.fst_add,Prod.snd_add] at h
      omega
    obtain ⟨a, ha, rfl⟩ := rr_top_is_head L hL q hq hy
    exact rr_head_head_ne a b ha hb heq

/-- OLD native station / NEXT emitted return. Only the next tail has
small enough y to meet the old station, and lies strictly beyond its
last possible high store column. -/
theorem travel_SR (L : Nat) (hL : 2 ≤ L) (p : Parity) (b v : Bool)
    (c : Nat) (hc : c < L) (a : Ent) (ha : a ∈ Tile.Construction.Travel.J.entsT p b v)
    (q : Pt) (hq : q ∈ trvCells (L-1)) :
    sx (32*(c:Int)) a.c ≠ up17 q := by
  obtain ⟨hay0,hay1,hax,-,-⟩ := station_bounds p b v a ha
  intro he
  have hx := congrArg (fun z : Pt => z.1) he
  have hy := congrArg (fun z : Pt => z.2.1) he
  rcases route_cases L hL q hq with hh | ht | hf | hm | hh
  · subst q
    simp [sx,up17,headCell,sh] at hx hy
    have hhigh : 16 ≤ a.c.2.1 := by omega
    have hax5 := hax hhigh
    omega
  · obtain ⟨t,ht,rfl⟩ := ht
    have hty : 2 ≤ t.2.1 := (show ∀ x ∈ tailC, 2 ≤ x.2.1 from by decide) t ht
    have htx := (Tile.Construction.Passes.Out.BtermLiftJ.tail_geom).2.1 t ht
    simp [sx,up17,sh] at hx hy
    have hhigh : 16 ≤ a.c.2.1 := by omega
    have hax5 := hax hhigh
    omega
  · obtain ⟨t,ht,rfl⟩ := hf
    have hty := (seg_y .first t ht).1
    simp [sx,up17,sh] at hy
    omega
  · obtain ⟨j,hj0,hjL,t,ht,rfl⟩ := hm
    have hty := (seg_y .middle t ht).1
    simp [sx,up17,sh] at hy
    omega
  · obtain ⟨t,ht,rfl⟩ := hh
    have hty := (head_box t ht).2.2.1
    simp [sx,up17,sh] at hy
    omega

/-- Exact source projection, retaining the reset-tail head and excluding
its prospective next LU. No parity, spelling or key is changed. -/
theorem travel_route_cells (w : WordVersion) (p : Parity)
    (mode : Tile.Construction.Travel.TrvKey.Mode)
    (key : Tile.Construction.Travel.TrvKey.Key)
    (live : Tile.Construction.Travel.TrvControl.finalKey (Engine.finalState (.travel mode) w.bits) =
        some (.live key))
    (turn : Fin 4) :
    ((SourcePiece.travelRoute w p mode key live).moves turn).map
      (fun a => Tile.Construction.Passes.Lift.Lift1J.P3 a.1) = trvCells (w.bits.length-1) := by
  have h := congrArg (List.map Tile.Construction.Passes.Lift.Lift1J.P3)
    (Tile.Construction.Travel.Consistent.route_positions w p mode key live turn)
  simp only [List.map_cons,List.map_map,Function.comp_def] at h
  change ((SourcePiece.travelRoute w p mode key live).moves turn).map
    (fun a => Tile.Construction.Passes.Lift.Lift1J.P3 a.1) = headCell (w.bits.length-1) ::
      (Tile.Construction.Passes.Out.BtermLiftJ.bodyM (w.bits.length-1)).map
          (fun a => Tile.Construction.Passes.Lift.Lift1J.P3 a.1) at h
  rw [Tile.Construction.Passes.Out.LiftConsistent.BtermStations.bodyM_positions] at h
  exact h

/-- Membership retains the exact column's read/written bits or the exact
emitted return geometry. It does not adjoin a prospective LU. -/
theorem travel_move_geometry (w : WordVersion) (p : Parity)
    (mode : Tile.Construction.Travel.TrvKey.Mode) (turn : Fin 4)
        (a : Tile.Construction.Passes.Out.OutgoingSource.StringMove)
    (ha : a ∈ (Tile.Construction.Arm.Passes.travelPieces w p mode).flatMap
        (fun P => P.moves turn)) :
    (∃ (c : Fin w.bits.length) (e : Ent),
      e ∈ Tile.Construction.Travel.J.entsT p w.bits[c.val]
        (Tile.Construction.Travel.TrvControl.written (Engine.stateAt (.travel mode) w.bits c.val)
            w.bits[c.val]) ∧
      Tile.Construction.Passes.Lift.Lift1J.P3 a.1 = sx (32*(c.val:Int)) e.c) ∨
    Tile.Construction.Passes.Lift.Lift1J.P3 a.1 ∈ trvCells (w.bits.length-1) := by
  classical
  obtain ⟨P,hP,haP⟩ := List.mem_flatMap.mp ha
  simp only [Tile.Construction.Arm.Passes.travelPieces,List.mem_append,List.mem_map] at hP
  rcases hP with ⟨c,-,rfl⟩ | hP
  · have hpos := List.mem_map_of_mem (f := Prod.fst) haP
    rw [Tile.Construction.Travel.Consistent.station_positions] at hpos
    obtain ⟨e,he,hea⟩ := List.mem_map.mp hpos
    left
    refine ⟨c,e,he,?_⟩
    rw [←hea]
    rfl
  · by_cases hex : ∃ key, Tile.Construction.Travel.TrvControl.finalKey
      (Engine.finalState (.travel mode) w.bits) =
        some (.live key)
    · rw [dif_pos hex] at hP
      have hpiece := List.mem_singleton.mp hP
      subst P
      right
      rw [←travel_route_cells w p mode hex.choose hex.choose_spec turn]
      exact List.mem_map_of_mem haP
    · rw [dif_neg hex] at hP
      cases hP

/-- All four local source combinations for the actual written next word.
Only the SS branch needs output-bit coupling; RS/RR use the strict width
bound and exact emitted body. This is before native-frame placement. -/
theorem travel_written_next_local_ne (w : WordVersion) (p : Parity)
    (mode mode' : Tile.Construction.Travel.TrvKey.Mode) (turn : Fin 4) (hL : 2 ≤ w.bits.length)
    (a b : Tile.Construction.Passes.Out.OutgoingSource.StringMove)
    (ha : a ∈ (Tile.Construction.Arm.Passes.travelPieces w p mode).flatMap (fun P => P.moves turn))
    (hb : b ∈ (Tile.Construction.Arm.Passes.travelPieces
        (w.write (Engine.output (.travel mode) w.bits))
      p.flip mode').flatMap (fun P => P.moves turn)) :
    a.1 ≠ Tile.Checker.TreeStock.pos 0 17 0 + b.1 := by
  intro he
  have hpt : Tile.Construction.Passes.Lift.Lift1J.P3 a.1 =
      up17 (Tile.Construction.Passes.Lift.Lift1J.P3 b.1) := by
    have h := congrArg Tile.Construction.Passes.Lift.Lift1J.P3 he
    simpa [Tile.Construction.Passes.Lift.Lift1J.P3,Tile.Checker.TreeStock.pos,Pi.add_apply,up17]
        using h
  rcases travel_move_geometry w p mode turn a ha with ⟨c,x,hx,hax⟩ | haR
  · rcases travel_move_geometry (w.write (Engine.output (.travel mode) w.bits)) p.flip mode' turn b
      hb
      with ⟨d,z,hz,hbz⟩ | hbR
    · have hcouple : c.val = d.val →
          (w.write (Engine.output (.travel mode) w.bits)).bits[d.val] =
            Tile.Construction.Travel.TrvControl.written (Engine.stateAt (.travel mode) w.bits c.val)
                w.bits[c.val] := by
        intro hcd
        simpa only [WordVersion.write,←hcd] using travel_output_get w.bits mode c.val c.isLt
      rw [hax,hbz] at hpt
      exact station_pair_positions_ne p _ _ _ _ x z hx hz c.val d.val hcouple hpt
    · have hbR' : Tile.Construction.Passes.Lift.Lift1J.P3 b.1 ∈ trvCells (w.bits.length-1) := by
        simpa only [WordVersion.write,Tile.Construction.Passes.Delay.Generation.output_length] using
            hbR
      rw [hax] at hpt
      exact travel_SR w.bits.length hL p _ _ c.val c.isLt x hx _ hbR' hpt
  · rcases travel_move_geometry (w.write (Engine.output (.travel mode) w.bits)) p.flip mode' turn b
      hb
      with ⟨d,z,hz,hbz⟩ | hbR
    · have hd : d.val < w.bits.length := by
        simpa only [WordVersion.write,Tile.Construction.Passes.Delay.Generation.output_length] using
            d.isLt
      rw [hbz] at hpt
      exact travel_RS w.bits.length hL p.flip _ _ d.val hd z hz _ haR hpt
    · have hbR' : Tile.Construction.Passes.Lift.Lift1J.P3 b.1 ∈ trvCells (w.bits.length-1) := by
        simpa only [WordVersion.write,Tile.Construction.Passes.Delay.Generation.output_length] using
            hbR
      exact travel_RR w.bits.length hL _ _ haR hbR' hpt

/-- Only the bits determine the TRAVEL position projection. This asserts no
word-version, source-occurrence or full-tile equality. -/
theorem travelPos_bits_congr (w w' : WordVersion) (p : Parity)
    (mode : Tile.Construction.Travel.TrvKey.Mode) (turn : Fin 4) (hbits : w.bits = w'.bits) :
    TravelPos w p mode turn = TravelPos w' p mode turn := by
  classical
  rcases w with ⟨sender,anchor,job,version,bits⟩
  rcases w' with ⟨sender',anchor',job',version',bits'⟩
  cases hbits
  simp only [TravelPos,Tile.Construction.Arm.Passes.travelPieces,List.flatMap_append,
    List.flatMap_map,Function.comp_def,SourcePiece.moves]
  all_goals split_ifs <;> rfl

/-- The checked four-way native geometry accepts the actual next bit list,
without strengthening that bit relation to equality of word metadata. -/
theorem travel_written_next_bits_local_ne (w w' : WordVersion) (p : Parity)
    (mode mode' : Tile.Construction.Travel.TrvKey.Mode) (turn : Fin 4) (hL : 2 ≤ w.bits.length)
    (hbits : w'.bits = Engine.output (.travel mode) w.bits)
    (a b : Tile.Construction.Passes.Out.OutgoingSource.StringMove)
    (ha : a ∈ (Tile.Construction.Arm.Passes.travelPieces w p mode).flatMap fun P => P.moves turn)
    (hb : b ∈ (Tile.Construction.Arm.Passes.travelPieces w' p.flip mode').flatMap fun P =>
        P.moves turn) :
    a.1 ≠ Tile.Checker.TreeStock.pos 0 17 0 + b.1 := by
  have hpos : b.1 ∈ TravelPos w' p.flip mode' turn := List.mem_map_of_mem hb
  rw [travelPos_bits_congr w' (w.write (Engine.output (.travel mode) w.bits))
    p.flip mode' turn hbits] at hpos
  obtain ⟨b',hb',he⟩ := List.mem_map.mp hpos
  have hn := travel_written_next_local_ne w p mode mode' turn hL a b' ha hb'
  simpa only [he] using hn

end Tile.Construction.Travel.AdjacentConsistent



end

-- source: Tile.Construction.Arm.Consistent
section

set_option autoImplicit false

namespace Tile.Construction.Arm.Consistent

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame SourcePiece StringMove RunContext RunKind DelayRun)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root)

open Tile.Construction.Passes.Out.OutgoingLegs (Seg segAt legAt)

open Tile.Construction.Passes.Out.OutgoingEnvelope (At fr)

open Tile.Construction.Passes.Out.OutgoingFrames (ptOf legFrame)

/-- The actual invariant fixes the native frame, including DELAY's
original entry frame and generation, without any occurrence metadata. -/
theorem at_frame_eq {n : Nat} {root : Root} {bay : Fin 3} {s idx i : Nat}
    {ctx : RunContext} {f : NativeFrame} (hA : At n root bay s idx i ctx f) :
    f = fr n root bay s idx i := by
  obtain ⟨hidx,-,-,-,hcl⟩ := hA
  cases hseg : segAt bay idx with
  | out => rw [hseg] at hcl; exact hcl.2.1
  | lift => rw [hseg] at hcl; exact hcl.1
  | trv j => rw [hseg] at hcl; exact hcl.1
  | tdm j => rw [hseg] at hcl; exact hcl.1
  | tdn => rw [hseg] at hcl; exact hcl.1
  | dly j =>
    rw [hseg] at hcl
    obtain ⟨run,hctx,hf,hF,hg,-,-,-⟩ := hcl
    obtain ⟨-,hdz,-⟩ := Tile.Construction.Passes.Out.OutgoingLegs.dly_leg n bay hidx hseg
    have hF0 : run.entryFrame = legFrame n
        (Tile.Construction.Encoding.GridLayout.slice.embed root.word.sender) s (legAt n bay idx)
            0 := by
      rw [hF]
      unfold fr
      simp
    rw [hf,Tile.Construction.Passes.Out.OutgoingFrames.delay_frame n run hF0 hdz,hg]
    rfl

/-- Extract the installed source box directly from the same branch proof
as o_envelope. No box or liveness assumption is exposed to its caller. -/
theorem at_source_local_box {n : Nat} {root : Root} {bay : Fin 3} {s idx i : Nat}
    {P : SourcePiece} {f : NativeFrame} {a : StringMove}
    (hA : At n root bay s idx i P.context f) (ha : a ∈ P.moves f.turn) :
    f = fr n root bay s idx i ∧ LocalBox n (segAt bay idx) (ptOf a.1) := by
  refine ⟨at_frame_eq hA,?_⟩
  obtain ⟨hidx,-,hlen,-,hcl⟩ := hA
  have hL : 1 ≤ P.context.word.bits.length := by
    rw [hlen]
    have := Tile.Construction.Passes.Out.OutgoingEnvelope.two_le_L n
    omega
  have hstd : (∀ run, P.context.kind ≠ .delay run) →
      Tile.Construction.Chain.Footprint.stdBox n (ptOf a.1) := by
    intro hk
    have hb := Tile.Construction.Passes.Out.OutgoingEnvelope.std_piece_box P hk hL f.turn ha
    rw [hlen] at hb
    exact hb
  cases hseg : segAt bay idx with
  | out =>
    rw [hseg] at hcl
    change Tile.Construction.Chain.Footprint.stdBox n (ptOf a.1)
    apply hstd
    intro run hk
    rw [hcl.2.2.1] at hk
    cases hk
  | lift =>
    rw [hseg] at hcl
    change Tile.Construction.Chain.Footprint.stdBox n (ptOf a.1)
    apply hstd
    intro run hk
    rcases hcl.2 with ⟨-,⟨p,hp⟩,-⟩ | ⟨-,⟨p,hp⟩,-⟩ | ⟨-,⟨p,hp⟩,-⟩ <;>
      rw [hp] at hk <;> cases hk
  | trv j =>
    rw [hseg] at hcl
    change Tile.Construction.Chain.Footprint.stdBox n (ptOf a.1)
    apply hstd
    intro run hk
    obtain ⟨-,-,⟨p,hp⟩,-⟩ := hcl
    rw [hp] at hk
    cases hk
  | tdm j =>
    rw [hseg] at hcl
    change Tile.Construction.Chain.Footprint.stdBox n (ptOf a.1)
    apply hstd
    intro run hk
    obtain ⟨-,hi,p,hp,-⟩ := hcl
    rw [hp] at hk
    cases hk
  | tdn =>
    rw [hseg] at hcl
    change Tile.Construction.Chain.Footprint.stdBox n (ptOf a.1)
    apply hstd
    intro run hk
    obtain ⟨-,hi,p,hp,-⟩ := hcl
    rw [hp] at hk
    cases hk
  | dly j =>
    rw [hseg] at hcl
    obtain ⟨run,hctx,-,-,-,-,-,-⟩ := hcl
    have hk : P.context.kind = .delay run := by rw [hctx]
    have hrl : run.word.bits.length = Tile.Construction.Model.Scale.wordLengthR5 n := by
        rw [←hlen,hctx]
    have hb := Tile.Construction.Passes.Delay.Cube.delay_moves_box P run hk
      (by rw [hrl]; have := Tile.Construction.Passes.Out.OutgoingEnvelope.two_le_L n; omega) f.turn
          ha
    rw [hrl] at hb
    change Tile.Construction.Passes.Delay.Cube.dlyBoxR n (ptOf a.1)
    exact hb

end Tile.Construction.Arm.Consistent



end

-- source: Tile.Construction.Passes.Tdm.ShearBoundaryConsistent
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdm.ShearBoundaryConsistent

open Tile.ATAM Tile.Geometry

open Tile.Construction.Passes.Lift.Lift1J (Pt Ent)

open Tile.Construction.Passes.Out.BtermLiftJ (P sh tailC segC headPiece headCell)

open Tile.Construction.Travel.AdjacentConsistent (trvCells)

theorem middle_mem (q : Pt) (hq : q ∈ segC .middle) (k m : Nat)
    (hk : 1 ≤ k) (hkm : k ≤ m) : q + sh k ∈ Tile.Construction.Passes.Out.BtermLiftJ.segsC m := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [Tile.Construction.Passes.Out.BtermLiftJ.segsC,List.mem_append]
    by_cases he : k=m+1
    · left
      exact List.mem_map.mpr ⟨q,hq,by rw [he]⟩
    · exact Or.inr (ih (by omega))

open Tile.Construction.Passes.Out.OutgoingSource (SourcePiece WordVersion Engine StringMove)

open Tile.Construction.Passes.Lift.Lift1J (Parity)

open Tile.Construction.Chain.LiftOutBox (sx)

open Tile.Construction.Travel.AdjacentConsistent (up17)

/-- Exact old emitted membership, using existing station and body source
projections and the existing whole-piece box producer. -/
theorem travel_geometry (w : WordVersion) (p : Parity)
    (mode : Tile.Construction.Travel.TrvKey.Mode) (turn : Fin 4) (hL : 2 ≤ w.bits.length)
    (a : StringMove) (ha : a ∈ (Tile.Construction.Arm.Passes.travelPieces w p mode).flatMap
      (fun P => P.moves turn)) : TravelGeometry w p mode a.1 ∧ a.1 1 ≤ 25 := by
  classical
  obtain ⟨piece,hpiece,ham⟩ := List.mem_flatMap.mp ha
  simp only [Tile.Construction.Arm.Passes.travelPieces,List.mem_append,List.mem_map] at hpiece
  rcases hpiece with ⟨c,_,rfl⟩ | hpiece
  · have hp := List.mem_map_of_mem (f := Prod.fst) ham
    rw [Tile.Construction.Travel.Consistent.station_positions] at hp
    obtain ⟨e,he,heq⟩ := List.mem_map.mp hp
    exact ⟨Or.inl ⟨c,e,he,by rw [←heq]; rfl⟩,
      (Tile.Construction.Transport.PieceBoxStations.travelStation_box w p mode c turn ham).2.2.2.1⟩
  · by_cases hex : ∃ key, Tile.Construction.Travel.TrvControl.finalKey
      (Engine.finalState (.travel mode) w.bits) =
        some (.live key)
    · rw [dif_pos hex] at hpiece
      have hpiece' := List.mem_singleton.mp hpiece
      subst piece
      refine ⟨Or.inr ?_,?_⟩
      · rw [←Tile.Construction.Travel.AdjacentConsistent.travel_route_cells w p mode hex.choose
          hex.choose_spec turn]
        exact List.mem_map_of_mem ham
      · exact (Tile.Construction.Transport.PieceBoxRoutes.travelRoute_box w p mode hex.choose
          hex.choose_spec
          (by omega) turn ham).2.2.2.1
    · rw [dif_neg hex] at hpiece
      cases hpiece

theorem par_toBool (p : Parity) : Tile.Construction.Passes.Tdn.StructJ.par p.toBool=p := by
  cases p <;> rfl

/-- The four old/new source comparisons use the checked unsheared
SS/SR/RS/RR lemmas only after the actual new source has entered its low band. -/
theorem travel_negative_local_ne (w w' : WordVersion) (p : Parity)
    (mode : Tile.Construction.Travel.TrvKey.Mode) (turn : Fin 4) (hL : 2 ≤ w.bits.length)
    (hbits : w'.bits=Engine.output (.travel mode) w.bits)
    (a b : StringMove)
    (ha : a ∈ (Tile.Construction.Arm.Passes.travelPieces w p mode).flatMap (fun P => P.moves turn))
    (hb : b.1 1 ≤ 8 → LowGeometry w' p.flip.toBool b.1) :
    a.1 ≠ Tile.Checker.TreeStock.pos 0 17 0 + b.1 := by
  obtain ⟨hga,hay⟩ := travel_geometry w p mode turn hL a ha
  have hlen : w'.bits.length=w.bits.length := by
    rw [hbits,Tile.Construction.Passes.Delay.Generation.output_length]
  intro he
  have hpt : Tile.Construction.Passes.Lift.Lift1J.P3 a.1 =
      up17 (Tile.Construction.Passes.Lift.Lift1J.P3 b.1) := by
    have hh := congrArg Tile.Construction.Passes.Lift.Lift1J.P3 he
    simpa [Tile.Construction.Passes.Lift.Lift1J.P3,Tile.Checker.TreeStock.pos,Pi.add_apply,up17]
        using hh
  have hby : b.1 1 ≤ 8 := by
    have hh := congrFun he (1:Fin 3)
    change a.1 1 = 17+b.1 1 at hh
    omega
  have hgb := hb hby
  simp only [LowGeometry,par_toBool] at hgb
  rcases hga with ⟨c,x,hx,hax⟩ | haR
  · rcases hgb with ⟨d,z,hz,hbz⟩ | hbR
    · have hc : c.val=d.val → w'.bits[d.val] =
          Tile.Construction.Travel.TrvControl.written (Engine.stateAt (.travel mode) w.bits c.val)
              w.bits[c.val] := by
        intro hcd
        simpa only [hbits,←hcd] using Tile.Construction.Travel.AdjacentConsistent.travel_output_get
            w.bits mode c.val c.isLt
      rw [hax,hbz] at hpt
      exact Tile.Construction.Travel.AdjacentConsistent.station_pair_positions_ne p _ _ _ _ x z hx
          hz _ _ hc hpt
    · rw [hlen] at hbR
      rw [hax] at hpt
      exact Tile.Construction.Travel.AdjacentConsistent.travel_SR _ hL p _ _ c.val c.isLt x hx _ hbR
          hpt
  · rcases hgb with ⟨d,z,hz,hbz⟩ | hbR
    · rw [hbz] at hpt
      exact Tile.Construction.Travel.AdjacentConsistent.travel_RS _ hL p.flip _ _ d.val
        (by rw [←hlen]; exact d.isLt) z hz _ haR hpt
    · rw [hlen] at hbR
      exact Tile.Construction.Travel.AdjacentConsistent.travel_RR _ hL _ _ haR hbR hpt

theorem un7_sx (d : Int) (q : Pt) : un7 (sx d q)=sx d (un7 q) := rfl

theorem positive_station_high_checked (p : Parity) (b : Bool) :
    ((Tile.Construction.Passes.Lift.Lift1J.ents p b b).filter (fun e => decide (16 ≤ e.c.2.1))).all
      (fun e => decide (un7 e.c ∈ (Tile.Construction.Travel.J.entsT p b b).map Ent.c)) = true := by
  cases p <;> cases b <;> decide

/-- The original COPY shape keeps the north17 construction; only the
outer +7 shear is undone for original high-band vertices. -/
theorem copy_station_high_unshift (p : Parity) (b : Bool) (e : Ent)
    (he : e ∈ Tile.Construction.Passes.Lift.Lift1J.ents p b b) (hy : 16 ≤ e.c.2.1) :
    un7 e.c ∈ (Tile.Construction.Travel.J.entsT p b b).map Ent.c := by
  exact of_decide_eq_true (List.all_eq_true.mp (positive_station_high_checked p b) e
    (List.mem_filter.mpr ⟨he,by simpa only [decide_eq_true_eq] using hy⟩))

theorem positive_tail_below :
    positiveTail.all (fun q => decide (q.2.1 < 16)) = true := by decide

theorem positive_segment_high_checked (first : Bool) :
    ((positiveSegment first).filter (fun q => decide (16 ≤ q.2.1))).all
      (fun q => decide (un7 q + (-31,0,0) ∈ segC (if first then .first else .middle))) = true := by
  cases first <;> decide

/-- This is the actual emitted HR block, without the prospective LU. -/
theorem positive_head_high_checked :
    (positiveHead.filter (fun q => decide (16 ≤ q.2.1))).all
      (fun q => decide (un7 q + (1,0,0) ∈ headPiece.map Prod.fst)) = true := by decide

theorem high_member {xs : List Pt} {q : Pt} {F : Pt → Prop} [DecidablePred F]
    (h : (xs.filter (fun q => decide (16 ≤ q.2.1))).all (fun q => decide (F q)) = true)
    (hq : q ∈ xs) (hy : 16 ≤ q.2.1) : F q :=
  of_decide_eq_true (List.all_eq_true.mp h q
    (List.mem_filter.mpr ⟨hq,by simpa only [decide_eq_true_eq] using hy⟩))

theorem positive_route_cells (L : Nat) :
    (Tile.Construction.Passes.Lift.Lift1RouteJ.routeR L).map
        Tile.Construction.Passes.Lift.PaintLiftGeom.cellOf =
      positiveTail.map (sx (32*(L:Int)-32)) ++
      (List.range L).reverse.flatMap (fun i =>
        (positiveSegment (decide (i+1=L))).map (sx (32*(i:Int)))) ++ positiveHead := by
  simp only [Tile.Construction.Passes.Lift.Lift1RouteJ.routeR,List.map_append,List.map_flatMap,
    Tile.Construction.Passes.Lift.PaintLiftGeom.txR_cells,positiveTail,positiveSegment,positiveHead]

theorem positive_offset (q : Pt) (k : Nat) :
    un7 (sx (32*(k:Int)) q) = (un7 q+(-31,0,0))+sh (k+1) := by
  apply Prod.ext
  · simp [un7,sx,sh]; ring
  · apply Prod.ext <;> simp [un7,sx,sh]

/-- The high band of the actual emitted positive route. Symbolic
segment repetitions are preserved, and HR contains no next-pass LU. -/
theorem copy_route_high_unshift (L : Nat) (hL : 2 ≤ L) (q : Pt)
    (hq : q ∈ (Tile.Construction.Passes.Lift.Lift1RouteJ.routeR L).map
        Tile.Construction.Passes.Lift.PaintLiftGeom.cellOf)
    (hy : 16 ≤ q.2.1) : un7 q ∈ trvCells (L-1) := by
  have hlen : L-1+1=L := by omega
  rw [positive_route_cells] at hq
  simp only [List.mem_append,List.mem_flatMap,List.mem_map,List.mem_reverse,List.mem_range] at hq
  change un7 q ∈ headCell (L-1) ::
      Tile.Construction.Passes.Out.LiftConsistent.BtermStations.bodyCells (L-1)
  simp only [List.mem_cons,Tile.Construction.Passes.Out.LiftConsistent.BtermStations.bodyCells,hlen,
    List.mem_append,List.mem_map]
  rcases hq with (⟨a,ha,rfl⟩ | ⟨i,hi,⟨a,ha,rfl⟩⟩) | ha
  · have hlo := of_decide_eq_true (List.all_eq_true.mp positive_tail_below a ha)
    change a.2.1 < 16 at hlo
    change 16 ≤ a.2.1 at hy
    omega
  · have hm := high_member (positive_segment_high_checked (decide (i+1=L))) ha hy
    have hoff := positive_offset a i
    by_cases he : i+1=L
    · simp only [he,decide_true,ite_true] at hm
      exact Or.inr (Or.inr (Or.inl ⟨_,hm,by simpa only [he] using hoff.symm⟩))
    · simp only [decide_eq_false_iff_not.mpr he,ite_false] at hm
      exact Or.inr (Or.inr (Or.inr (Or.inl
        (hoff ▸ middle_mem _ hm (i+1) (L-1) (by omega) (by omega)))))
  · have hm := high_member positive_head_high_checked ha hy
    obtain ⟨v,hv,hve⟩ := List.mem_map.mp hm
    refine Or.inr (Or.inr (Or.inr (Or.inr ⟨_,⟨v,hv,hve⟩,?_⟩)))
    apply Prod.ext
    · simp [sh]
    · apply Prod.ext <;> simp [sh]

/-- Indexed COPY station membership retains the actual input bit;
the general stations membership theorem deliberately forgets this data. -/
theorem copy_stations_member (p : Parity) :
    ∀ (bits : List Bool) (i : Nat) (q : Pt),
      q ∈ Tile.Construction.Chain.LiftOutBox.stations (Tile.Construction.Chain.LiftOutBox.liftSt
          (Tile.Construction.Passes.Lift.PaintLiftGeom.tabOdd p))
        i (bits.map (fun b => (b,b))) →
      ∃ (c : Fin bits.length) (e : Ent), e ∈ Tile.Construction.Passes.Lift.Lift1J.ents p bits[c.val]
          bits[c.val] ∧
        q = sx (32*((i+c.val:Nat):Int)) e.c := by
  intro bits
  induction bits with
  | nil => intro i q hq; simp [Tile.Construction.Chain.LiftOutBox.stations] at hq
  | cons b bits ih =>
    intro i q hq
    simp only [List.map_cons,Tile.Construction.Chain.LiftOutBox.stations,List.mem_append,
        List.mem_map] at hq
    rcases hq with ⟨u,hu,rfl⟩ | hq
    · rw [Tile.Construction.Passes.Lift.CopyConsistent.station_template] at hu
      obtain ⟨e,he,rfl⟩ := List.mem_map.mp hu
      exact ⟨⟨0,by simp⟩,e,he,by simp only [Nat.add_zero]⟩
    · obtain ⟨c,e,he,heq⟩ := ih (i+1) q hq
      refine ⟨⟨c.val+1,by simp only [List.length_cons]; omega⟩,e,?_,?_⟩
      · simpa only [List.getElem_cons_succ] using he
      · have hi : i+1+c.val=i+(c.val+1) := by omega
        simpa only [hi] using heq

/-- Actual full COPY source membership, projected after undoing only
its outer high-band shear. The original row bit and column remain indexed. -/
theorem copy_high_geometry (w : WordVersion) (p : Parity)
    (j : Tile.Construction.Passes.Lift.CopyFamily.Pass)
        (mu : Tile.Construction.Passes.Lift.CopyFamily.Mode) (turn : Fin 4)
    (hL : 2 ≤ w.bits.length) (a : StringMove)
    (ha : a ∈ (SourcePiece.copy w p j mu).moves turn) (hy : 16 ≤ a.1 1) :
    (∃ (c : Fin w.bits.length) (e : Ent), e ∈ Tile.Construction.Travel.J.entsT p w.bits[c.val]
        w.bits[c.val] ∧
      un7 (Tile.Construction.Passes.Lift.Lift1J.P3 a.1)=sx (32*(c.val:Int)) e.c) ∨
    un7 (Tile.Construction.Passes.Lift.Lift1J.P3 a.1) ∈ trvCells (w.bits.length-1) := by
  have hw : w.bits ≠ [] := by intro he; rw [he] at hL; simp at hL
  have hp := List.mem_map_of_mem (f := fun a : StringMove =>
      Tile.Construction.Passes.Lift.Lift1J.P3 a.1) ha
  simp only [SourcePiece.moves,List.map_map,Function.comp_def] at hp
  change Tile.Construction.Passes.Lift.Lift1J.P3 a.1 ∈
      (Tile.Construction.Passes.Lift.CopyFamily.shearedPass p j mu w.bits).map
      Tile.Construction.Passes.Lift.PaintLiftGeom.cellOf at hp
  rw [Tile.Construction.Passes.Lift.PaintLiftGeom.copy_pass_cells p j mu w.bits hw] at hp
  simp only [Tile.Construction.Chain.LiftOutBox.liftPass,List.length_map,List.mem_append] at hp
  rcases hp with hs | hr
  · obtain ⟨c,e,he,heq⟩ := copy_stations_member p w.bits 0 _ hs
    have hey : 16 ≤ e.c.2.1 := by
      change 16 ≤ (Tile.Construction.Passes.Lift.Lift1J.P3 a.1).2.1 at hy
      rw [heq] at hy
      exact hy
    obtain ⟨z,hz,hze⟩ := List.mem_map.mp (copy_station_high_unshift p _ e he hey)
    left
    refine ⟨c,z,hz,?_⟩
    rw [heq,un7_sx,←hze]
    simp only [Nat.zero_add]
  · right
    rw [←Tile.Construction.Passes.Lift.PaintLiftGeom.route_cells
        (Tile.Construction.Passes.Lift.PaintLiftGeom.tabOdd p) w.bits.length (by omega)] at hr
    exact copy_route_high_unshift _ hL _ hr hy

theorem travel_y_lower (w : WordVersion) (p : Parity)
    (mode : Tile.Construction.Travel.TrvKey.Mode) (turn : Fin 4) (hL : 2 ≤ w.bits.length)
    (a : StringMove) (ha : a ∈ (Tile.Construction.Arm.Passes.travelPieces w p mode).flatMap
      (fun P => P.moves turn)) : -1 ≤ a.1 1 := by
  classical
  obtain ⟨piece,hpiece,ham⟩ := List.mem_flatMap.mp ha
  simp only [Tile.Construction.Arm.Passes.travelPieces,List.mem_append,List.mem_map] at hpiece
  rcases hpiece with ⟨c,_,rfl⟩ | hpiece
  · exact (Tile.Construction.Transport.PieceBoxStations.travelStation_box w p mode c turn ham).2.2.1
  · by_cases hex : ∃ key, Tile.Construction.Travel.TrvControl.finalKey
      (Engine.finalState (.travel mode) w.bits) =
        some (.live key)
    · rw [dif_pos hex] at hpiece
      have hpiece' := List.mem_singleton.mp hpiece
      subst piece
      exact (Tile.Construction.Transport.PieceBoxRoutes.travelRoute_box w p mode hex.choose
          hex.choose_spec
        (by omega) turn ham).2.2.1
    · rw [dif_neg hex] at hpiece
      cases hpiece

/-- Original COPY1 versus the actual TRAVEL entry word at shift +17/+7.
Only bit lists are coupled; no full-tile or word metadata equality is inferred. -/
theorem copy1_travel_bits_local_ne (w w' : WordVersion) (p : Parity)
    (mode' : Tile.Construction.Travel.TrvKey.Mode) (turn : Fin 4) (hL : 2 ≤ w.bits.length)
    (hbits : w'.bits=w.bits) (a b : StringMove)
    (ha : a ∈ (SourcePiece.copy w p 1 false).moves turn)
    (hb : b ∈ (Tile.Construction.Arm.Passes.travelPieces w' p.flip mode').flatMap
        (fun P => P.moves turn)) :
    a.1 ≠ Tile.Checker.TreeStock.pos 0 17 7+b.1 := by
  have hL' : 2 ≤ w'.bits.length := by rw [hbits]; exact hL
  have hby := travel_y_lower w' p.flip mode' turn hL' b hb
  intro he
  have hay : 16 ≤ a.1 1 := by
    have hy := congrFun he (1:Fin 3)
    change a.1 1=17+b.1 1 at hy
    omega
  have hpt : un7 (Tile.Construction.Passes.Lift.Lift1J.P3 a.1)=up17
      (Tile.Construction.Passes.Lift.Lift1J.P3 b.1) := by
    have hh := congrArg (fun q => un7 (Tile.Construction.Passes.Lift.Lift1J.P3 q)) he
    simpa [un7,Tile.Construction.Passes.Lift.Lift1J.P3,Tile.Checker.TreeStock.pos,Pi.add_apply,up17]
        using hh
  have hga := copy_high_geometry w p 1 false turn hL a ha hay
  have hgb := (travel_geometry w' p.flip mode' turn hL' b hb).1
  rcases hga with ⟨c,x,hx,hax⟩ | haR
  · rcases hgb with ⟨d,z,hz,hbz⟩ | hbR
    · have hc : c.val=d.val → w'.bits[d.val]=w.bits[c.val] := by
        intro hcd
        simp only [hbits,hcd]
      rw [hax,hbz] at hpt
      exact Tile.Construction.Travel.AdjacentConsistent.station_pair_positions_ne p _ _ _ _ x z hx
          hz _ _ hc hpt
    · rw [hbits] at hbR
      rw [hax] at hpt
      exact Tile.Construction.Travel.AdjacentConsistent.travel_SR _ hL p _ _ c.val c.isLt x hx _ hbR
          hpt
  · rcases hgb with ⟨d,z,hz,hbz⟩ | hbR
    · rw [hbz] at hpt
      exact Tile.Construction.Travel.AdjacentConsistent.travel_RS _ hL p.flip _ _ d.val
        (by rw [←hbits]; exact d.isLt) z hz _ haR hpt
    · rw [hbits] at hbR
      exact Tile.Construction.Travel.AdjacentConsistent.travel_RR _ hL _ _ haR hbR hpt

end Tile.Construction.Passes.Tdm.ShearBoundaryConsistent



end

-- source: Tile.Construction.Arm.AdjacentConsistent
section

set_option autoImplicit false

namespace Tile.Construction.Arm.AdjacentConsistent

open Tile.ATAM Tile.Geometry

open Tile.Checker.TreeStock (pos)

open Tile.Construction.Passes.Out.OutgoingSource (SourcePiece StringMove WordVersion RunContext RunKind NativeFrame Engine)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root)

open Tile.Construction.Passes.Out.OutgoingEnvelope (At fr cK mk0 wTrv)

open Tile.Construction.Passes.Out.OutgoingLegs (segAt legAt len)

open Tile.Construction.Travel.Word (stageVal stageWord chainVals slot)

open Tile.Construction.Travel.RouteOK (modeAt)

open Tile.Construction.Passes.Fan.StructuralWord (chainId)

theorem place_inj (f : NativeFrame) : Function.Injective f.place := by
  intro a b h
  apply QuarterTurn.rotatePosition_injective (Tile.Construction.Native.QT.rhoPow f.turn.val)
  exact add_left_cancel h

theorem shift_shift (f : NativeFrame) (a b : Position 3) :
    (f.shift a).shift b = f.shift (a+b) :=
  congrArg (fun origin => (⟨origin,f.turn⟩ : NativeFrame))
    (Tile.Construction.Tower.PredSeams.frame_shift_place f a b)

theorem fr_shift_to (n : Nat) (root : Root) (bay : Fin 3)
    (s idx i j : Nat) (hdz : (legAt n bay idx).dz = 0) :
    (fr n root bay s idx i).shift (pos 0 (17*((j:Int)-i)) 0) =
      fr n root bay s idx j := by
  have h := Tile.Construction.Passes.Out.OutgoingFrames.legFrame_advance n
    (Tile.Construction.Encoding.GridLayout.slice.embed root.word.sender) s (legAt n bay idx)
    (i:Int) ((j:Int)-i)
  have hi : (i:Int)+((j:Int)-i) = j := by ring
  simpa only [fr,hdz,zero_mul,hi] using h

/-- Native frame difference across an actual TRAVEL-to-TRAVEL interface,
with arbitrary original pass indices. -/
theorem travel_frames
    {n : Nat} {root : Root} {bay : Fin 3} {s idx i j stage : Nat}
    {P Q : SourcePiece} {f g : NativeFrame}
    (hseg : segAt bay idx = .trv stage)
    (hnextseg : segAt bay (idx+1) = .trv (stage+1))
    (hA : At n root bay s idx i P.context f)
    (hB : At n root bay s (idx+1) j Q.context g) :
    g = f.shift (pos 0 (17*((stageVal n (chainId bay) stage:Int)+1+j-i)) 0) := by
  obtain ⟨_,hhi,hdz⟩ := Tile.Construction.Passes.Out.OutgoingLegs.trv_leg n bay hA.1 hseg
  obtain ⟨_,_,hdz'⟩ := Tile.Construction.Passes.Out.OutgoingLegs.trv_leg n bay hB.1 hnextseg
  have h0 := fr_shift_to n root bay s idx i (stageVal n (chainId bay) stage) hdz
  have h1 := Tile.Construction.Passes.Out.OutgoingEnvelope.seam' n root bay s hB.1
    (Tile.Construction.Passes.Out.OutgoingEnvelope.not_dly_trv hseg) hhi hdz
  have h2 := fr_shift_to n root bay s (idx+1) 0 j hdz'
  rw [Tile.Construction.Arm.Consistent.at_frame_eq hA,
      Tile.Construction.Arm.Consistent.at_frame_eq hB]
  calc
    fr n root bay s (idx+1) j =
        (fr n root bay s (idx+1) 0).shift (pos 0 (17*(j:Int)) 0) := by
      simpa only [Nat.cast_zero,sub_zero] using h2.symm
    _ = ((fr n root bay s idx (stageVal n (chainId bay) stage)).shift (pos 0 17 0)).shift
        (pos 0 (17*(j:Int)) 0) := by rw [h1]
    _ = (((fr n root bay s idx i).shift
        (pos 0 (17*((stageVal n (chainId bay) stage:Int)-i)) 0)).shift (pos 0 17 0)).shift
        (pos 0 (17*(j:Int)) 0) := by rw [h0]
    _ = (fr n root bay s idx i).shift
        (pos 0 (17*((stageVal n (chainId bay) stage:Int)+1+j-i)) 0) := by
      rw [shift_shift,shift_shift]
      congr 1
      funext d
      fin_cases d <;> simp [pos] <;> ring

theorem travel_source_mem (P : SourcePiece) (w : WordVersion)
    (p : Tile.Construction.Passes.Delay.Control.Parity)
        (mode : Tile.Construction.Travel.TrvKey.Mode)
    (hc : P.context = ⟨w,.travel p mode⟩) (turn : Fin 4)
    (a : StringMove) (ha : a ∈ P.moves turn) :
    a ∈ (Tile.Construction.Arm.Passes.travelPieces w p mode).flatMap fun P => P.moves turn := by
  classical
  cases P
  case travelStation w0 p0 mode0 c =>
    simp only [SourcePiece.context,RunContext.mk.injEq,RunKind.travel.injEq] at hc
    obtain ⟨rfl,rfl,rfl⟩ := hc
    apply List.mem_flatMap.mpr
    refine ⟨.travelStation w0 p0 mode0 c,?_,ha⟩
    exact List.mem_append_left _ (List.mem_map.mpr ⟨c,List.mem_finRange c,rfl⟩)
  case travelRoute w0 p0 mode0 key live =>
    simp only [SourcePiece.context,RunContext.mk.injEq,RunKind.travel.injEq] at hc
    obtain ⟨rfl,rfl,rfl⟩ := hc
    have hex : ∃ key, Tile.Construction.Travel.TrvControl.finalKey
        (Engine.finalState (.travel mode0) w0.bits) =
        some (.live key) := ⟨key,live⟩
    have hchoice : hex.choose = key :=
      Tile.Construction.Travel.TrvControl.FinalKey.live.inj
          (Option.some.inj (hex.choose_spec.symm.trans live))
    apply List.mem_flatMap.mpr
    refine ⟨.travelRoute w0 p0 mode0 key live,?_,ha⟩
    simp only [Tile.Construction.Arm.Passes.travelPieces,dif_pos hex,List.mem_append,
        List.mem_singleton,hchoice]
    exact Or.inr trivial
  all_goals simp [SourcePiece.context] at hc

/-- Original same-root At witnesses supply the output bits, parity and
frames needed by the checked four-way native TRAVEL geometry. This covers
all three adjacent distinct TRAVEL-leg interfaces without metadata equality. -/
theorem adjacent_travel_legs_source_ne
    {n : Nat} {root : Root} {bay : Fin 3} {s idx i j stage : Nat}
    {P Q : SourcePiece} {f g : NativeFrame} {a b : StringMove}
    (hseg : segAt bay idx = .trv stage)
    (hnextseg : segAt bay (idx+1) = .trv (stage+1))
    (hA : At n root bay s idx i P.context f)
    (hB : At n root bay s (idx+1) j Q.context g)
    (ha : a ∈ P.moves f.turn) (hb : b ∈ Q.moves g.turn) :
    f.place a.1 ≠ g.place b.1 := by
  have hclA := hA.2.2.2.2
  have hclB := hB.2.2.2.2
  rw [hseg] at hclA
  rw [hnextseg] at hclB
  obtain ⟨_,hi,⟨p,hkind⟩,hbits⟩ := hclA
  obtain ⟨_,hj,⟨p',hkind'⟩,hbits'⟩ := hclB
  have hframe := travel_frames hseg hnextseg hA hB
  intro he
  rw [hframe,Tile.Construction.Tower.PredSeams.frame_shift_place] at he
  have hp := place_inj f he
  have boxA := (Tile.Construction.Arm.Consistent.at_source_local_box hA ha).2
  have boxB := (Tile.Construction.Arm.Consistent.at_source_local_box hB hb).2
  rw [hseg] at boxA
  rw [hnextseg] at boxB
  change Tile.Construction.Chain.Footprint.stdBox n
      (Tile.Construction.Passes.Out.OutgoingFrames.ptOf a.1) at boxA
  change Tile.Construction.Chain.Footprint.stdBox n
      (Tile.Construction.Passes.Out.OutgoingFrames.ptOf b.1) at boxB
  have hy := congrFun hp (1 : Fin 3)
  simp [pos] at hy
  have hfinal : i = stageVal n (chainId bay) stage ∧ j=0 := by
    have haY := boxA.2.2.1
    have haY' := boxA.2.2.2.1
    have hbY := boxB.2.2.1
    have hbY' := boxB.2.2.2.1
    change -1 ≤ a.1 1 at haY
    change a.1 1 ≤ 25 at haY'
    change -1 ≤ b.1 1 at hbY
    change b.1 1 ≤ 25 at hbY'
    constructor <;> omega
  obtain ⟨rfl,rfl⟩ := hfinal
  have hparA := hA.2.2.2.1
  have hparB := hB.2.2.2.1
  rw [hkind] at hparA
  rw [hkind'] at hparB
  change p.toBool = _ at hparA
  change p'.toBool = _ at hparB
  rw [Tile.Construction.Passes.Out.OutgoingEnvelope.phi_succ_trv hA.1 hseg] at hparB
  have hpar : p'=p.flip := by
    have ht : p'.toBool = p.flip.toBool := by
      rw [Tile.Construction.Passes.Out.OutgoingEnvelope.toBool_flip']
      exact hparB.trans (Tile.Construction.Passes.Out.OutgoingEnvelope.bit_flip hparA).symm
    cases p <;> cases p' <;> cases ht <;> rfl
  subst p'
  have hprogram : stage+1 < (chainVals n (chainId bay)).length ∧
      Tile.Construction.Travel.RouteOK.prog (slot (chainId bay) stage+1) = some .n := by
    obtain ⟨_,hn⟩ := Tile.Construction.Passes.Out.OutgoingLegs.next_trv n bay hA.1 hseg
    rcases hn with ⟨hlen,hpk⟩ | ⟨_,hsn,_⟩
    · rcases hpk with ⟨hpk,hsn⟩ | ⟨hpk,hsn⟩ | ⟨hpk,hsn⟩
      · exact ⟨hlen,hpk⟩
      · rw [hnextseg] at hsn; cases hsn
      · rw [hnextseg] at hsn; cases hsn
    · rw [hnextseg] at hsn; cases hsn
  have hout := (Tile.Construction.Travel.Word.travel_exit (cK root bay) (mk0 root bay) n
    (chainId bay) stage hprogram.1 .n hprogram.2 rfl).1
  have hcouple : Q.context.word.bits = Engine.output
      (.travel (modeAt (stageVal n (chainId bay) stage) (stageVal n (chainId bay) stage)))
      P.context.word.bits := by
    rw [hbits,hbits']
    exact hout.symm
  have hctxA : P.context = ⟨P.context.word,.travel p
      (modeAt (stageVal n (chainId bay) stage) (stageVal n (chainId bay) stage))⟩ :=
    congrArg (fun k => RunContext.mk P.context.word k) hkind
  have hctxB : Q.context = ⟨Q.context.word,.travel p.flip
      (modeAt (stageVal n (chainId bay) (stage+1)) 0)⟩ :=
    congrArg (fun k => RunContext.mk Q.context.word k) hkind'
  have hturn : g.turn=f.turn := by rw [hframe]; rfl
  have ha' := travel_source_mem P P.context.word p _ hctxA f.turn a ha
  have hb' := travel_source_mem Q Q.context.word p.flip _ hctxB f.turn b
    (by simpa only [hturn] using hb)
  apply Tile.Construction.Travel.AdjacentConsistent.travel_written_next_bits_local_ne
    P.context.word Q.context.word p _ _ f.turn
    (by rw [hA.2.2.1]; exact Tile.Construction.Passes.Out.OutgoingEnvelope.two_le_L n)
    hcouple a b ha' hb'
  simpa [pos] using hp

theorem fr_shift_any (n : Nat) (root : Root) (bay : Fin 3)
    (s idx i j : Nat) :
    (fr n root bay s idx i).shift
      (pos 0 (17*((j:Int)-i)) ((legAt n bay idx).dz*((j:Int)-i))) =
        fr n root bay s idx j := by
  have h := Tile.Construction.Passes.Out.OutgoingFrames.legFrame_advance n
    (Tile.Construction.Encoding.GridLayout.slice.embed root.word.sender) s (legAt n bay idx)
    (i:Int) ((j:Int)-i)
  have hi : (i:Int)+((j:Int)-i)=j := by ring
  simpa only [fr,hi] using h

/-- Frame transport keeps the successor leg's actual internal shear;
only after collision narrowing will its first index be zero. -/
theorem travel_successor_frames
    {n : Nat} {root : Root} {bay : Fin 3} {s idx i j stage : Nat}
    {P Q : SourcePiece} {f g : NativeFrame}
    (hseg : segAt bay idx = .trv stage)
    (hA : At n root bay s idx i P.context f)
    (hB : At n root bay s (idx+1) j Q.context g) :
    g = f.shift (pos 0 (17*((stageVal n (chainId bay) stage:Int)+1+j-i))
      ((legAt n bay (idx+1)).dz*j)) := by
  obtain ⟨_,hhi,hdz⟩ := Tile.Construction.Passes.Out.OutgoingLegs.trv_leg n bay hA.1 hseg
  have h0 := fr_shift_to n root bay s idx i (stageVal n (chainId bay) stage) hdz
  have h1 := Tile.Construction.Passes.Out.OutgoingEnvelope.seam' n root bay s hB.1
    (Tile.Construction.Passes.Out.OutgoingEnvelope.not_dly_trv hseg) hhi hdz
  have h2 := fr_shift_any n root bay s (idx+1) 0 j
  rw [Tile.Construction.Arm.Consistent.at_frame_eq hA,
      Tile.Construction.Arm.Consistent.at_frame_eq hB]
  calc
    fr n root bay s (idx+1) j = (fr n root bay s (idx+1) 0).shift
        (pos 0 (17*(j:Int)) ((legAt n bay (idx+1)).dz*j)) := by
      simpa only [Nat.cast_zero,sub_zero] using h2.symm
    _ = ((fr n root bay s idx (stageVal n (chainId bay) stage)).shift (pos 0 17 0)).shift
        (pos 0 (17*(j:Int)) ((legAt n bay (idx+1)).dz*j)) := by rw [h1]
    _ = (((fr n root bay s idx i).shift
        (pos 0 (17*((stageVal n (chainId bay) stage:Int)-i)) 0)).shift (pos 0 17 0)).shift
        (pos 0 (17*(j:Int)) ((legAt n bay (idx+1)).dz*j)) := by rw [h0]
    _ = (fr n root bay s idx i).shift _ := by
      rw [shift_shift,shift_shift]
      congr 1
      funext d
      fin_cases d <;> simp [pos] <;> ring

theorem travel_successor_narrow
    {n : Nat} {root : Root} {bay : Fin 3} {s idx i j stage : Nat}
    {P Q : SourcePiece} {f g : NativeFrame} {a b : StringMove}
    (hseg : segAt bay idx = .trv stage)
    (hA : At n root bay s idx i P.context f)
    (hB : At n root bay s (idx+1) j Q.context g)
    (ha : a ∈ P.moves f.turn) (hb0 : -1 ≤ b.1 1) (hb1 : b.1 1 ≤ 25)
    (he : f.place a.1=g.place b.1) :
    i=stageVal n (chainId bay) stage ∧ j=0 ∧ g=f.shift (pos 0 17 0) := by
  have hf := travel_successor_frames hseg hA hB
  rw [hf,Tile.Construction.Tower.PredSeams.frame_shift_place] at he
  have hp := place_inj f he
  have hy := congrFun hp (1:Fin 3)
  simp [pos] at hy
  have hc := hA.2.2.2.2
  rw [hseg] at hc
  have hi := hc.2.1
  have box := (Tile.Construction.Arm.Consistent.at_source_local_box hA ha).2
  rw [hseg] at box
  change Tile.Construction.Chain.Footprint.stdBox n
      (Tile.Construction.Passes.Out.OutgoingFrames.ptOf a.1) at box
  have ha0 := box.2.2.1
  have ha1 := box.2.2.2.1
  change -1 ≤ a.1 1 at ha0
  change a.1 1 ≤ 25 at ha1
  have hh : i=stageVal n (chainId bay) stage ∧ j=0 := by constructor <;> omega
  refine ⟨hh.1,hh.2,?_⟩
  simpa only [hh.1,hh.2,Nat.cast_zero,mul_zero,add_zero,add_sub_cancel_left,mul_one] using hf

theorem tdn_source_mem (P : SourcePiece) (w : WordVersion)
    (j : Tile.Construction.Passes.Tdn.Core.Pass) (p : Bool) (hc : P.context=⟨w,.tdn j p⟩)
    (turn : Fin 4) (a : StringMove) (ha : a ∈ P.moves turn) :
    a ∈ (Tile.Construction.Arm.Passes.passPieces ⟨w,.tdn j p⟩).flatMap (fun P => P.moves turn) := by
  cases P
  case tdnStation w0 j0 p0 c =>
    simp only [SourcePiece.context,RunContext.mk.injEq,RunKind.tdn.injEq] at hc
    obtain ⟨rfl,rfl,rfl⟩ := hc
    exact List.mem_flatMap.mpr ⟨_,List.mem_append_left _
      (List.mem_map.mpr ⟨c,List.mem_finRange c,rfl⟩),ha⟩
  case tdnRoute w0 j0 p0 =>
    simp only [SourcePiece.context,RunContext.mk.injEq,RunKind.tdn.injEq] at hc
    obtain ⟨rfl,rfl,rfl⟩ := hc
    exact List.mem_flatMap.mpr ⟨_,List.mem_append_right _ (List.mem_singleton_self _),ha⟩
  all_goals simp [SourcePiece.context] at hc

/-- All three original final TRAVEL-to-TDN interfaces. Canonical content
is used only by the source's final output theorem; metadata stay separate. -/
theorem travel_tdn_legs_source_ne
    {code : Tile.Simulation.CanonicalTargetCode 2} {hcode : code.Valid} {root : Root}
    {bay : Fin 3} {s idx i j stage : Nat} {P Q : SourcePiece}
    {f g : NativeFrame} {a b : StringMove}
    (hc : Tile.Construction.Dispatch.Anchor.CanonicalRoot code hcode root)
    (hseg : segAt bay idx=.trv stage) (hnextseg : segAt bay (idx+1)=.tdn)
    (hA : At code.tiles.length root bay s idx i P.context f)
    (hB : At code.tiles.length root bay s (idx+1) j Q.context g)
    (ha : a ∈ P.moves f.turn) (hb : b ∈ Q.moves g.turn) :
    f.place a.1 ≠ g.place b.1 := by
  intro he
  have boxB := (Tile.Construction.Arm.Consistent.at_source_local_box hB hb).2
  rw [hnextseg] at boxB
  obtain ⟨rfl,rfl,hframe⟩ := travel_successor_narrow hseg hA hB ha
    boxB.2.2.1 boxB.2.2.2.1 he
  have hclA := hA.2.2.2.2
  have hclB := hB.2.2.2.2
  rw [hseg] at hclA
  rw [hnextseg] at hclB
  obtain ⟨_,_,⟨p,hkind⟩,hbits⟩ := hclA
  obtain ⟨_,hj,pN,hkind',hbits'⟩ := hclB
  have hparA := hA.2.2.2.1
  have hparB := hB.2.2.2.1
  rw [hkind] at hparA
  rw [hkind'] at hparB
  change p.toBool=_ at hparA
  change pN=_ at hparB
  rw [Tile.Construction.Passes.Out.OutgoingEnvelope.phi_succ_trv hA.1 hseg] at hparB
  have hpar : pN=p.flip.toBool := by
    rw [Tile.Construction.Passes.Out.OutgoingEnvelope.toBool_flip']
    exact hparB.trans (Tile.Construction.Passes.Out.OutgoingEnvelope.bit_flip hparA).symm
  rw [hpar] at hkind'
  have hlast : stage+1=(chainVals code.tiles.length (chainId bay)).length ∧
      ∃ pk, Tile.Construction.Travel.RouteOK.prog (slot (chainId bay) stage+1)=some pk ∧
          pk.isTdn=true := by
    obtain ⟨_,hn⟩ := Tile.Construction.Passes.Out.OutgoingLegs.next_trv code.tiles.length bay hA.1
        hseg
    rcases hn with ⟨_,hn⟩ | ⟨hlen,_,pk,hpk,ht,_⟩
    · rcases hn with ⟨_,hs⟩ | ⟨_,hs⟩ | ⟨_,hs⟩ <;> rw [hnextseg] at hs <;> cases hs
    · exact ⟨hlen,pk,hpk,ht⟩
  obtain ⟨pk,hpk,ht⟩ := hlast.2
  have hout := (Tile.Construction.Travel.Word.travel_last (cK root bay) (mk0 root bay)
    code.tiles.length (chainId bay) stage
        (Tile.Construction.Passes.Out.OutgoingEnvelope.canonical_cb hc)
    hlast.1 pk hpk ht).1
  have hcouple : Q.context.word.bits=Engine.output
      (.travel (modeAt (stageVal code.tiles.length (chainId bay) stage)
        (stageVal code.tiles.length (chainId bay) stage))) P.context.word.bits := by
    rw [hbits,hbits']
    exact hout.symm
  have hctxA : P.context=⟨P.context.word,.travel p _⟩ :=
    congrArg (fun k => RunContext.mk P.context.word k) hkind
  have hctxB : Q.context=⟨Q.context.word,.tdn ⟨_,hj⟩ p.flip.toBool⟩ :=
    congrArg (fun k => RunContext.mk Q.context.word k) hkind'
  have hturn : g.turn=f.turn := by rw [hframe]; rfl
  have ha' := travel_source_mem P P.context.word p _ hctxA f.turn a ha
  have hb' := tdn_source_mem Q Q.context.word _ _ hctxB f.turn b (by simpa only [hturn] using hb)
  apply Tile.Construction.Passes.Tdm.ShearBoundaryConsistent.travel_tdn_bits_local_ne P.context.word
      Q.context.word p _ _
    f.turn (by rw [hA.2.2.1]; exact Tile.Construction.Passes.Out.OutgoingEnvelope.two_le_L _)
        hcouple a b ha' hb'
  rw [hframe,Tile.Construction.Tower.PredSeams.frame_shift_place] at he
  exact place_inj f he

theorem lift_travel_frames
    {n : Nat} {root : Root} {bay : Fin 3} {s i j : Nat}
    {P Q : SourcePiece} {f g : NativeFrame}
    (hA : At n root bay s 1 i P.context f)
    (hB : At n root bay s 2 j Q.context g) :
    g=f.shift (pos 0 (17*(3+(j:Int)-i)) (7*(3-(i:Int)))) := by
  have hseg := Tile.Construction.Passes.Out.OutgoingLegs.seg_one bay
  obtain ⟨_,hhi,hdz⟩ := Tile.Construction.Passes.Out.OutgoingLegs.lift_leg n bay hA.1 hseg
  obtain ⟨_,_,hdz'⟩ := Tile.Construction.Passes.Out.OutgoingLegs.trv_leg n bay hB.1
    (Tile.Construction.Passes.Out.OutgoingLegs.seg_two bay)
  have h0 := fr_shift_any n root bay s 1 i 2
  have h1 := Tile.Construction.Passes.Out.OutgoingEnvelope.seam' n root bay s hB.1
    (Tile.Construction.Passes.Out.OutgoingEnvelope.not_dly_lift hseg) hhi hdz
  have h2 := fr_shift_to n root bay s 2 0 j hdz'
  rw [Tile.Construction.Arm.Consistent.at_frame_eq hA,
      Tile.Construction.Arm.Consistent.at_frame_eq hB]
  calc
    fr n root bay s 2 j = (fr n root bay s 2 0).shift (pos 0 (17*(j:Int)) 0) := by
      simpa only [Nat.cast_zero,sub_zero] using h2.symm
    _ = ((fr n root bay s 1 2).shift (pos 0 17 7)).shift (pos 0 (17*(j:Int)) 0) := by rw [h1]
    _ = (((fr n root bay s 1 i).shift (pos 0 (17*(2-(i:Int))) (7*(2-(i:Int))))).shift
        (pos 0 17 7)).shift (pos 0 (17*(j:Int)) 0) := by
      rw [←h0,hdz]
      simp only [Nat.cast_ofNat]
    _ = (fr n root bay s 1 i).shift _ := by
      rw [shift_shift,shift_shift]
      congr 1
      funext d
      fin_cases d <;> simp [pos] <;> ring

theorem copy_source_move (P : SourcePiece)
    (p : Tile.Construction.Passes.Delay.Control.Parity)
    (hk : P.context.kind=.copy p 1 false) (turn : Fin 4) (a : StringMove)
    (ha : a ∈ P.moves turn) : a ∈ (SourcePiece.copy P.context.word p 1 false).moves turn := by
  cases P
  case copy w0 p0 j0 mu0 =>
    simp only [SourcePiece.context,RunKind.copy.injEq] at hk
    obtain ⟨rfl,rfl,rfl⟩ := hk
    exact ha
  all_goals simp [SourcePiece.context] at hk

/-- The three original LIFT-leg exits are actual COPY1 sources. The
canonical root supplies only the first TRAVEL bit list; all final/first,
parity and +17/+7 frame data are derived from the two original At witnesses. -/
theorem lift_travel_legs_source_ne
    {code : Tile.Simulation.CanonicalTargetCode 2} {hcode : code.Valid} {root : Root}
    {bay : Fin 3} {s i j : Nat} {P Q : SourcePiece} {f g : NativeFrame} {a b : StringMove}
    (hc : Tile.Construction.Dispatch.Anchor.CanonicalRoot code hcode root)
    (hA : At code.tiles.length root bay s 1 i P.context f)
    (hB : At code.tiles.length root bay s 2 j Q.context g)
    (ha : a ∈ P.moves f.turn) (hb : b ∈ Q.moves g.turn) :
    f.place a.1 ≠ g.place b.1 := by
  have hseg := Tile.Construction.Passes.Out.OutgoingLegs.seg_one bay
  have hnextseg := Tile.Construction.Passes.Out.OutgoingLegs.seg_two bay
  have hf := lift_travel_frames hA hB
  intro he
  rw [hf,Tile.Construction.Tower.PredSeams.frame_shift_place] at he
  have hp := place_inj f he
  have hy := congrFun hp (1:Fin 3)
  simp [pos] at hy
  have hclA := hA.2.2.2.2
  rw [hseg] at hclA
  have hi : i ≤ 2 := by
    rcases hclA.2 with ⟨hi,_,_⟩ | ⟨hi,_,_⟩ | ⟨hi,_,_⟩ <;> omega
  have boxA := (Tile.Construction.Arm.Consistent.at_source_local_box hA ha).2
  have boxB := (Tile.Construction.Arm.Consistent.at_source_local_box hB hb).2
  rw [hseg] at boxA
  rw [hnextseg] at boxB
  have hay0 := boxA.2.2.1
  have hay1 := boxA.2.2.2.1
  have hby0 := boxB.2.2.1
  have hby1 := boxB.2.2.2.1
  change -1 ≤ a.1 1 at hay0
  change a.1 1 ≤ 25 at hay1
  change -1 ≤ b.1 1 at hby0
  change b.1 1 ≤ 25 at hby1
  have hfinal : i=2 ∧ j=0 := by constructor <;> omega
  obtain ⟨rfl,rfl⟩ := hfinal
  have hframe : g=f.shift (pos 0 17 7) := by simpa using hf
  have hkindbits : (∃ p, P.context.kind=.copy p 1 false) ∧
      P.context.word.bits=Tile.Construction.Passes.Out.OutgoingEnvelope.wLift root bay := by
    rcases hclA.2 with ⟨hi,_,_⟩ | ⟨hi,_,_⟩ | ⟨_,hk,hbits⟩
    · omega
    · omega
    · exact ⟨hk,hbits⟩
  obtain ⟨⟨p,hkind⟩,hbits⟩ := hkindbits
  have hclB := hB.2.2.2.2
  rw [hnextseg] at hclB
  obtain ⟨_,_,⟨p',hkind'⟩,hbits'⟩ := hclB
  have hparA := hA.2.2.2.1
  have hparB := hB.2.2.2.1
  rw [hkind] at hparA
  rw [hkind'] at hparB
  change p.toBool=_ at hparA
  change p'.toBool=_ at hparB
  norm_num only [Tile.Construction.Passes.Out.OutgoingEnvelope.phi_one,
      Tile.Construction.Passes.Out.OutgoingEnvelope.phi_two] at hparA hparB
  have hpar : p'=p.flip := by
    have ht : p'.toBool=p.flip.toBool := by
      rw [Tile.Construction.Passes.Out.OutgoingEnvelope.toBool_flip']
      exact hparB.trans (Tile.Construction.Passes.Out.OutgoingEnvelope.bit_flip hparA).symm
    cases p <;> cases p' <;> cases ht <;> rfl
  subst p'
  have hcouple : Q.context.word.bits=P.context.word.bits := by
    rw [hbits,hbits']
    exact Tile.Construction.Travel.Word.stageWord_first (cK root bay) (mk0 root bay)
      code.tiles.length (chainId bay) (Tile.Construction.Passes.Out.OutgoingEnvelope.canonical_cb
          hc)
  have hctxB : Q.context=⟨Q.context.word,.travel p.flip _⟩ :=
    congrArg (fun k => RunContext.mk Q.context.word k) hkind'
  have hturn : g.turn=f.turn := by rw [hframe]; rfl
  have ha' := copy_source_move P p hkind f.turn a ha
  have hb' := travel_source_mem Q Q.context.word p.flip _ hctxB f.turn b
    (by simpa only [hturn] using hb)
  apply Tile.Construction.Passes.Tdm.ShearBoundaryConsistent.copy1_travel_bits_local_ne
      P.context.word Q.context.word p _
    f.turn (by rw [hA.2.2.1]; exact Tile.Construction.Passes.Out.OutgoingEnvelope.two_le_L _)
        hcouple a b ha' hb'
  simpa using hp

end Tile.Construction.Arm.AdjacentConsistent



end

-- source: Tile.Construction.Arm.WholeArmConsistent
section

set_option autoImplicit false

namespace Tile.Construction.Arm.WholeArmConsistent

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Checker.TreeStock (pos)

open Tile.Construction.Passes.Out.OutgoingSource (RunContext RunKind NativeFrame SourcePiece StringMove DelayRun HandoffTarget WordVersion OutExit EntryRef)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root)

open Tile.Construction.Passes.Out.OutgoingEnvelope (At fr wLift0)

open Tile.Construction.Passes.Out.OutgoingLegs (segAt legAt len tdnOff)

open Tile.Construction.Arm.Passes (passPieces passNext Adv liftPieces outPieces)

open Tile.Construction.Arm.Trajectory (ShortPair OrderedPair)

noncomputable section

theorem move_mem_pass
    {ctx : RunContext} {f : NativeFrame}
    {P : SourcePiece} {a : StringMove}
    (hP : P ∈ passPieces ctx) (ha : a ∈ P.moves f.turn) :
    (f.place a.1, a.2) ∈ passMoves ctx f := by
  apply List.mem_flatMap.mpr
  refine ⟨P, hP, ?_⟩
  unfold Tile.Construction.Intake.DeliveryMoves.placed
  exact List.mem_map.mpr ⟨a, ha, rfl⟩

theorem at_piece
    {n : Nat} {root : Root} {bay : Fin 3} {s idx i : Nat}
    {ctx : RunContext} {f : NativeFrame} {P : SourcePiece}
    (hA : At n root bay s idx i ctx f)
    (hP : P ∈ passPieces ctx) :
    At n root bay s idx i P.context f := by
  rw [Tile.Construction.Arm.Passes.pass_context ctx
    (fun run hk => Tile.Construction.Arm.Passes.at_delay hA run hk) P hP]
  exact hA

theorem place_inj (f : NativeFrame) :
    Function.Injective f.place := by
  intro a b h
  apply QuarterTurn.rotatePosition_injective (Tile.Construction.Native.QT.rhoPow f.turn.val)
  exact add_left_cancel h

theorem shift_shift (f : NativeFrame) (a b : Position 3) :
    (f.shift a).shift b = f.shift (a+b) :=
  congrArg (fun origin => (⟨origin,f.turn⟩ : NativeFrame))
    (Tile.Construction.Tower.PredSeams.frame_shift_place f a b)

theorem out_lift_frames
    {n : Nat} {root : Root} {bay : Fin 3} {s i j : Nat}
    {P Q : SourcePiece} {f g : NativeFrame}
    (hA : At n root bay s 0 i P.context f)
    (hB : At n root bay s 1 j Q.context g) :
    g = f.shift (pos 0 (17*(1+(j:Int))) (7*(j:Int))) := by
  have hcl := hA.2.2.2.2
  rw [Tile.Construction.Passes.Out.OutgoingLegs.seg_zero bay] at hcl
  have hi : i=0 := hcl.1
  subst i
  have ho := Tile.Construction.Passes.Out.OutgoingLegs.out_leg n bay hA.1
    (Tile.Construction.Passes.Out.OutgoingLegs.seg_zero bay)
  have hl := Tile.Construction.Passes.Out.OutgoingLegs.lift_leg n bay hB.1
    (Tile.Construction.Passes.Out.OutgoingLegs.seg_one bay)
  have h0 := Tile.Construction.Passes.Out.OutgoingEnvelope.seam' n root bay s
    (idx := 0) (i := 0) (by simpa using hB.1)
    (Tile.Construction.Passes.Out.OutgoingEnvelope.not_dly_out
      (Tile.Construction.Passes.Out.OutgoingLegs.seg_zero bay))
    ho.2.1 ho.2.2
  have hadv := Tile.Construction.Passes.Out.OutgoingFrames.legFrame_advance n
    (Tile.Construction.Encoding.GridLayout.slice.embed root.word.sender) s
    (legAt n bay 1) (0 : Int) (j : Int)
  have h1 :
      (fr n root bay s 1 0).shift
        (pos 0 (17*(j:Int)) (7*(j:Int))) =
      fr n root bay s 1 j := by
    simpa only [fr, Nat.cast_zero, hl.2.2, zero_add] using hadv
  rw [Tile.Construction.Arm.Consistent.at_frame_eq hA,
    Tile.Construction.Arm.Consistent.at_frame_eq hB]
  calc
    fr n root bay s 1 j =
        (fr n root bay s 1 0).shift
          (pos 0 (17*(j:Int)) (7*(j:Int))) := h1.symm
    _ = ((fr n root bay s 0 0).shift (pos 0 17 0)).shift
        (pos 0 (17*(j:Int)) (7*(j:Int))) := by
      rw [h0]
    _ = (fr n root bay s 0 0).shift
        (pos 0 (17*(1+(j:Int))) (7*(j:Int))) := by
      rw [shift_shift]
      congr 1
      funext d
      fin_cases d <;> simp [pos] <;> ring

theorem out_lift_collision_first
    {n : Nat} {root : Root} {bay : Fin 3} {s i j : Nat}
    {P Q : SourcePiece} {f g : NativeFrame} {a b : StringMove}
    (hA : At n root bay s 0 i P.context f)
    (hB : At n root bay s 1 j Q.context g)
    (ha : a ∈ P.moves f.turn) (hb : b ∈ Q.moves g.turn)
    (he : f.place a.1 = g.place b.1) :
    i=0 ∧ j=0 := by
  have hcl := hA.2.2.2.2
  rw [Tile.Construction.Passes.Out.OutgoingLegs.seg_zero bay] at hcl
  refine ⟨hcl.1, ?_⟩
  have hf := out_lift_frames hA hB
  rw [hf, Tile.Construction.Tower.PredSeams.frame_shift_place] at he
  have hp := place_inj f he
  have hy := congrFun hp (1 : Fin 3)
  simp [pos] at hy
  have boxA := (Tile.Construction.Arm.Consistent.at_source_local_box hA ha).2
  have boxB := (Tile.Construction.Arm.Consistent.at_source_local_box hB hb).2
  rw [Tile.Construction.Passes.Out.OutgoingLegs.seg_zero bay] at boxA
  rw [Tile.Construction.Passes.Out.OutgoingLegs.seg_one bay] at boxB
  have hay := boxA.2.2.2.1
  have hby := boxB.2.2.1
  change a.1 1 ≤ 25 at hay
  change -1 ≤ b.1 1 at hby
  omega

/-- This is equality of complete emitted LIFT lists. It does not assert
equality of the independent WordVersion metadata. -/
theorem lift_pass_bits_congr (w w' : WordVersion)
    (p : Tile.Construction.Passes.Delay.Control.Parity) (f : NativeFrame)
    (hb : w.bits = w'.bits) :
    passMoves ⟨w,.lift1 p⟩ f = passMoves ⟨w',.lift1 p⟩ f := by
  classical
  rcases w with ⟨sender,anchor,job,version,bits⟩
  rcases w' with ⟨sender',anchor',job',version',bits'⟩
  cases hb
  simp only [passMoves,passPieces,liftPieces]
  split_ifs <;> rfl

theorem lift_zero_kind_bits
    {n : Nat} {root : Root} {bay : Fin 3} {s : Nat}
    {ctx : RunContext} {f : NativeFrame}
    (hA : At n root bay s 1 0 ctx f) :
    ∃ p, ctx.kind=.lift1 p ∧ ctx.word.bits=wLift0 root bay := by
  have hcl := hA.2.2.2.2
  rw [Tile.Construction.Passes.Out.OutgoingLegs.seg_one] at hcl
  rcases hcl.2 with ⟨_,⟨p,hp⟩,hb⟩ | ⟨hi,_⟩ | ⟨hi,_⟩
  · exact ⟨p,hp,hb⟩
  · omega
  · omega

theorem lift_zero_pass_eq
    {n : Nat} {root : Root} {bay : Fin 3} {s : Nat}
    {ctx ctx' : RunContext} {f g : NativeFrame}
    (hA : At n root bay s 1 0 ctx f)
    (hB : At n root bay s 1 0 ctx' g) :
    passMoves ctx f = passMoves ctx' g := by
  obtain ⟨p,hp,hbits⟩ := lift_zero_kind_bits hA
  obtain ⟨q,hq,hbits'⟩ := lift_zero_kind_bits hB
  have hf : f=g := (Tile.Construction.Arm.Consistent.at_frame_eq hA).trans
    (Tile.Construction.Arm.Consistent.at_frame_eq hB).symm
  subst g
  have hpar : p.toBool=q.toBool := by
    have h1 := hA.2.2.2.1
    have h2 := hB.2.2.2.1
    rw [hp] at h1
    rw [hq] at h2
    exact h1.trans h2.symm
  have hpq : p=q := by
    cases p <;> cases q <;> cases hpar <;> rfl
  subst q
  have hc : ctx=⟨ctx.word,.lift1 p⟩ :=
    congrArg (fun k => RunContext.mk ctx.word k) hp
  have hc' : ctx'=⟨ctx'.word,.lift1 p⟩ :=
    congrArg (fun k => RunContext.mk ctx'.word k) hq
  rw [hc,hc']
  exact lift_pass_bits_congr _ _ p f (hbits.trans hbits'.symm)

theorem out_lift_zero_source_ne
    {n : Nat} {root : Root} {bay : Fin 3} {s : Nat}
    (w : WordVersion) (side : Fin 4) (odd : Bool) (f : NativeFrame)
    (hcb : root.content.cb=Tile.Construction.Seed.MacroSeedWord.seedCB n)
    (hA : At n root bay s 0 0 ⟨w,.out side odd⟩ f)
    (ctx' : RunContext) (g : NativeFrame)
    (hB : At n root bay s 1 0 ctx' g)
    {a b : Tile.Construction.Intake.DeliveryLinks.Move}
    (ha : a ∈ passMoves ⟨w,.out side odd⟩ f)
    (hb : b ∈ passMoves ctx' g) : a.1 ≠ b.1 := by
  classical
  have hex : Nonempty (OutExit w side odd) := by
    by_contra h
    simp [passMoves,passPieces,outPieces,h] at ha
  let ex : OutExit w side odd := Classical.choice hex
  let v : WordVersion := w.write (SourcePiece.bterm w side odd ex).output
  let cn : RunContext :=
    ⟨v,.lift1 (Tile.Construction.Passes.Delay.Control.Parity.ofBool (!odd))⟩
  let fn : NativeFrame := f.shift (pos 0 17 0)
  have hlast : (passPieces ⟨w,.out side odd⟩).getLast? =
      some (SourcePiece.bterm w side odd ex) := by
    simp only [passPieces,outPieces,dif_pos hex,List.getLast?_append,
      List.getLast?_cons_cons,List.getLast?_singleton,Option.some_or] <;> rfl
  have hhand : (SourcePiece.bterm w side odd ex).handoff f =
      some (.outgoing cn fn) := rfl
  have hn : passNext ⟨w,.out side odd⟩ f=some (.outgoing cn fn) := by
    simpa only [passNext,hlast,Option.bind_some] using hhand
  have hN : At n root bay s 1 0 cn fn :=
    Tile.Construction.Passes.Out.OutgoingEnvelope.handoff_out
      (piece := SourcePiece.bterm w side odd ex)
      hA (Tile.Construction.Passes.Out.OutgoingLegs.seg_zero bay) hhand
  have hbN : b ∈ passMoves cn fn := by
    rw [lift_zero_pass_eq hN hB]
    exact hb
  have hd := Tile.Construction.Passes.Out.LiftConsistent.out_lift_at_positions_disjoint
    w side odd f hcb hA cn fn hn
  intro he
  apply hd
  · exact List.mem_map_of_mem (f := Prod.fst) ha
  · rw [he]
    exact List.mem_map_of_mem (f := Prod.fst) hbN

/-- All three LIFT passes are included. The collision itself selects
LIFT0; its complete move list is transported to the true OUT successor. -/
theorem out_lift_source_ne
    {n : Nat} {root : Root} {bay : Fin 3} {s i j : Nat}
    {ctx ctx' : RunContext} {f g : NativeFrame}
    {P Q : SourcePiece} {a b : StringMove}
    (hcb : root.content.cb=Tile.Construction.Seed.MacroSeedWord.seedCB n)
    (hA : At n root bay s 0 i ctx f)
    (hB : At n root bay s 1 j ctx' g)
    (hP : P ∈ passPieces ctx) (hQ : Q ∈ passPieces ctx')
    (ha : a ∈ P.moves f.turn) (hb : b ∈ Q.moves g.turn) :
    f.place a.1 ≠ g.place b.1 := by
  intro he
  obtain ⟨hi,hj⟩ :=
    out_lift_collision_first (at_piece hA hP) (at_piece hB hQ)
      ha hb he
  subst i
  subst j
  rcases ctx with ⟨w,kind⟩
  have hcl := hA.2.2.2.2
  rw [Tile.Construction.Passes.Out.OutgoingLegs.seg_zero bay] at hcl
  have hk : kind = .out root.side (!root.fanParity) := hcl.2.2.1
  subst kind
  exact out_lift_zero_source_ne w root.side (!root.fanParity) f
    hcb hA ctx' g hB (move_mem_pass hP ha) (move_mem_pass hQ hb) he

theorem adjacent_interface {bay : Fin 3} {idx : Nat}
    (h : idx+1 < len bay) : AdjacentInterface bay idx := by
  have hlt : idx < len bay - 1 := by omega
  fin_cases bay <;>
    norm_num [len, Tile.Construction.Passes.Out.OutgoingLegs.segs] at hlt <;>
    interval_cases idx <;>
    first
    | exact .out_lift rfl
    | exact .lift_travel rfl
    | exact .travel_travel _ rfl rfl
    | exact .travel_delay _ rfl rfl
    | exact .travel_tdm rfl rfl
    | exact .tdm_delay _ rfl rfl
    | exact .delay_travel _ rfl rfl
    | exact .travel_tdn _ rfl rfl

theorem adjacent_source_ne_proof
    {code : CanonicalTargetCode 2} {hcode : code.Valid} {root : Root}
    {bay : Fin 3} {s idx i j : Nat}
    {ctx ctx' : RunContext} {f g : NativeFrame}
    {P Q : SourcePiece} {a b : StringMove}
    (hcanon : Tile.Construction.Dispatch.Anchor.CanonicalRoot code hcode root)
    (hA : At code.tiles.length root bay s idx i ctx f)
    (hB : At code.tiles.length root bay s (idx+1) j ctx' g)
    (hP : P ∈ passPieces ctx) (hQ : Q ∈ passPieces ctx')
    (ha : a ∈ P.moves f.turn) (hb : b ∈ Q.moves g.turn) :
    f.place a.1 ≠ g.place b.1 := by
  have hAP := at_piece hA hP
  have hBQ := at_piece hB hQ
  cases adjacent_interface hB.1 with
  | out_lift hidx =>
      subst idx
      exact out_lift_source_ne
        (Tile.Construction.Passes.Out.OutgoingEnvelope.canonical_cb hcanon) hA hB hP hQ ha hb
  | lift_travel hidx =>
      subst idx
      exact Tile.Construction.Arm.AdjacentConsistent.lift_travel_legs_source_ne
        hcanon hAP hBQ ha hb
  | travel_travel stage h0 h1 =>
      exact Tile.Construction.Arm.AdjacentConsistent.adjacent_travel_legs_source_ne
        h0 h1 hAP hBQ ha hb
  | travel_delay stage h0 h1 =>
      exact Tile.Construction.Passes.Delay.LegCrossConsistent.travel_delay_legs_source_ne
        h0 h1 hAP hBQ ha hb
  | travel_tdm hbay hidx =>
      subst bay
      subst idx
      exact Tile.Construction.Arm.AdjacentConsistent.travel_tdm_legs_source_ne
        hAP hBQ ha hb
  | tdm_delay stage h0 h1 =>
      exact Tile.Construction.Passes.Delay.LegCrossConsistent.tdm_delay_legs_source_ne
        h0 h1 hAP hBQ ha hb
  | delay_travel stage h0 h1 =>
      exact Tile.Construction.Passes.Delay.TurnConsistent.delay_travel_legs_source_ne h0 h1 hAP hBQ
          ha hb
  | travel_tdn stage h0 h1 =>
      exact Tile.Construction.Arm.AdjacentConsistent.travel_tdn_legs_source_ne
        hcanon h0 h1 hAP hBQ ha hb

open Tile.Blocks

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}

variable {G : (simulator code hcode hseed).State}
  {alpha : (code.system hcode).State}

variable {cert : LineageCertificate code hcode hseed G alpha}
  {x : Position 2} {u : TileType 2 (GluePort code.Label)}

end

end Tile.Construction.Arm.WholeArmConsistent



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Arm in
open Tile.Construction.Arm.WholeArmConsistent in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Simulation in
open Tile.Checker.TreeStock (pos) in
open Tile.Construction.Passes.Out.OutgoingSource (RunContext RunKind NativeFrame SourcePiece StringMove DelayRun HandoffTarget WordVersion OutExit EntryRef) in
open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root) in
open Tile.Construction.Passes.Out.OutgoingEnvelope (At fr wLift0) in
open Tile.Construction.Passes.Out.OutgoingLegs (segAt legAt len tdnOff) in
open Tile.Construction.Arm.Passes (passPieces passNext Adv liftPieces outPieces) in
open Tile.Construction.Arm.Trajectory (ShortPair OrderedPair) in
theorem solution :
    ∀ {code : CanonicalTargetCode 2} {hcode : code.Valid} {root : Root}
    {bay : Fin 3} {s idx i j : Nat}
    {ctx ctx' : RunContext} {f g : NativeFrame}
    {P Q : SourcePiece} {a b : StringMove}
    (hcanon : Tile.Construction.Dispatch.Anchor.CanonicalRoot code hcode root)
    (hA : At code.tiles.length root bay s idx i ctx f)
    (hB : At code.tiles.length root bay s (idx+1) j ctx' g)
    (hP : P ∈ passPieces ctx) (hQ : Q ∈ passPieces ctx')
    (ha : a ∈ P.moves f.turn) (hb : b ∈ Q.moves g.turn),
    f.place a.1 ≠ g.place b.1 :=
  @Tile.Construction.Arm.WholeArmConsistent.adjacent_source_ne_proof
end
