-- Prove2me | solution 1 for Tile.Construction.Passes.Out.OutgoingEntryCover.outgoing_entry_cover
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-25T22:34:02.383043+00:00
-- url     : https://prove2.me/submissions/47f19c82-0d03-43e8-a77f-539bdefc6bed

import Theorems.hex_0b.hex_b1.Thm_Tile_Construction_Passes_Out_OutgoingStationChain_route_station_writer
import Definitions.hex_95.hex_d5.Def_Tile_Construction_Intake_ProspectiveReceiver_grp
import Definitions.hex_53.hex_3f.Def_Tile_Construction_Passes_Delay_Lineage
import Definitions.hex_20.hex_ce.Def_Tile_Construction_Travel_StripWriters
import Definitions.hex_d1.hex_10.Def_Tile_Construction_Passes_Lift_CopyStripWriters
import Definitions.hex_c7.hex_78.Def_Tile_Construction_Passes_Tdn_StripWriters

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

-- source: Tile.Construction.Family.Frames
section

set_option autoImplicit false

namespace Tile.Construction.Family

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

namespace FrameAction

variable {Label : Type}

/-- On a frame-0 tile the standard rotation is the side tile: turned by `ρ^k`, every
label tagged `k` (`PassDriverReturnSides.sideTile`). -/
theorem standard_rotateTile_tag0 (Label₀ : Type) (k : Fin 4) (t : PhysicalTile 3 Label₀) :
    (standard Label₀).rotateTile k (GlueLift.liftTile (tag0 Label₀) t) =
      GlueLift.liftTile (fun l => (l, k))
        (Tile.ATAM.rotateTile (Tile.Construction.Native.QT.rhoPow k.val) t) := by
  have h0 : ∀ j : Fin 4, (0 : Fin 4) + j = j := by decide
  funext d
  simp only [rotateTile_apply, standard_rotDir_symm_apply, standard_rotLabel,
    GlueLift.liftTile_apply, Tile.ATAM.rotateTile, Option.map_map]
  congr 1
  funext l
  simp [tagAdd, tag0, h0]

end FrameAction

namespace Family

variable {Label : Type} [DecidableEq Label]

end Family

end Tile.Construction.Family



end

-- source: Tile.Construction.Passes.Lift.CopyFamily
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.CopyFamily

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lft1Control

open Tile.Construction.Passes.Lift.Lft1Spelling

open Tile.Construction.Passes.Lift.Lft1Shear

@[simp] theorem identity_written (b : Bool) :
    written identityState b = b := by cases b <;> decide

end Tile.Construction.Passes.Lift.CopyFamily



end

-- source: Tile.Construction.Passes.Out.BtermLiftJCell
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Out.BtermLiftJ

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.SelectKeyedRoute (xp xm yp ym zp zm)

theorem mem_dirs (d : Direction 3) : d ∈ dirs := by
  obtain ⟨a, s⟩ := d
  fin_cases a <;> cases s <;> simp [dirs, xp, xm, yp, ym, zp, zm]

end Tile.Construction.Passes.Out.BtermLiftJ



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

open Tile.Construction.Passes.Out.BtermLiftJ (dirs mem_dirs mv dv P)

open Tile.Construction.Passes.Fan.StructuralGuide (toward thisPoint prevPoint)

attribute [local irreducible] stockG

theorem tileEqB_sound {t t' : PhysicalTile 3 LL} (h : tileEqB t t' = true) : t = t' := by
  funext e
  have := (List.all_eq_true.mp h) e (mem_dirs e)
  simpa using this

theorem P_P3 (q : Position 3) : P (P3 q) = q := by
  funext i
  fin_cases i <;> rfl

end Tile.Construction.Passes.Lift.Lift1J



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

/-- Scheduled output phases place the deposit offset between 1 and 17.
This arithmetic fact is checked on the source 32-phase controller only. -/
theorem depositOffset_bounds : ∀ ph : Fin 32, outputPhase ph = true →
    1 ≤ depositOffset ph.val ∧ depositOffset ph.val ≤ 17 := by decide

end Tile.Construction.Passes.Delay.StageGeometry



end

-- source: Tile.Construction.Passes.Delay.DepositRepairGeometry
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositRepairGeometry

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Fan.StructuralGuide (Pt polyline axisSegment toward)

open Tile.Construction.Passes.Delay.StructuralRouteGeometry (depositOffset excursionCorners cleanCorners)

open Tile.Construction.Passes.Delay.PrefixGeometry

open Tile.Construction.Passes.Delay.PrefixAdjacency

/-- The final gate is reached from directly below, before its upward exit. -/
theorem final_suffix (ph : Nat) :
    ∃ pre, points ph true false true =
      pre ++ [(45,depositOffset ph+4,-1),(45,depositOffset ph+4,0)] := by
  rw [points,polyline_cleanCorners]
  have hy : depositOffset ph + 1 + 3 = depositOffset ph + 4 := by omega
  dsimp [corners,repairedExcursionCorners,excursionCorners,translate]
  simp only [List.map_cons,List.map_nil,List.take_succ_cons,List.take_zero,
    List.drop_succ_cons,List.drop_zero,List.cons_append,List.nil_append]
  simp only [translate,polyline,List.cons_append,List.drop_succ_cons,List.drop_zero,List.append_nil]
  norm_num [axisSegment]
  simp only [show List.range 6 = List.range 5 ++ [5] from List.range_succ,
    List.map_append,List.map_cons,List.map_nil,List.append_assoc]
  norm_num
  simp only [← List.cons_append,← List.append_assoc]
  simp only [hy]
  exact ⟨_,rfl⟩

theorem final_boundary_faces_distinct (ph : Nat) :
    toward (45,depositOffset ph+4,0) (45,depositOffset ph+4,-1) ≠
      Tile.Checker.TreeStock.zp := by
  have hm : depositOffset ph+4 ≠ depositOffset ph+4-1 := by omega
  simp [toward,hm,Tile.Checker.TreeStock.zm,Tile.Checker.TreeStock.zp]

end Tile.Construction.Passes.Delay.DepositRepairGeometry



end

-- source: Tile.Construction.Passes.Lift.Lift1J
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.Lift1J

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lft1Control

open Tile.Construction.Passes.Lift.Lft1Spelling (StoreEdge GuidePort northPortSpell guidePortSpell paritySpell resetStartSpell transitionOf)

open Tile.Construction.Passes.Out.BtermLiftJ (dirs mem_dirs mv dv P)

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

theorem relabel_relabel {α β γ : Type} (g : β → γ) (h : α → β) (t : PhysicalTile 3 α) :
    relabel g (relabel h t) = relabel (g ∘ h) t := by
  funext e
  simp [relabel, Option.map_map]

section SourcePass

open Tile.Construction.Passes.Lift.Lft1Shear (shearGo shearMoves shifted crossesUp crossesDown crossedGlue beforeBridge afterBridge bridgeMoves stationAt stationRun shearedPass orderedPass)

end SourcePass

section Seam

open Tile.Construction.Labels.StringReplaceCertificate

end Seam

end Tile.Construction.Passes.Lift.Lift1J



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

section Root

variable (root : Root)

theorem origin_pos {Lb : Type} [DecidableEq Lb] {D : Tile.Construction.Passes.Driver.Driver 3 Lb}
    {s : ℤ}
    (h : D.shift = pos s 0 0) (k : ℕ) : D.origin k = pos ((k : ℤ) * s) 0 0 := by
  funext a
  rw [Tile.Construction.Passes.Driver.Driver.origin_apply, h]
  fin_cases a <;> simp [pos]

theorem stationOrigin_pos {Lb : Type} [DecidableEq Lb]
    {D : Tile.Construction.Passes.Driver.Driver 3 Lb}
    (h : D.shift = pos (-32) 0 0) {L c : ℕ} (hc : c < L) :
    stationOrigin D L c = pos (32 * (c : ℤ)) 0 0 := by
  unfold stationOrigin
  rw [origin_pos h, origin_pos h]
  funext a
  fin_cases a <;> simp [pos, Position.translate_apply] <;> omega

theorem columnOrigin_eq {L c : ℕ} (hc : c < L) : columnOrigin L c = pos (32 * (c : ℤ)) 0 0 :=
  stationOrigin_pos rfl hc

end Root

end Tile.Construction.Passes.Fup.Links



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

theorem boundary_gate (μ : Mode) (p : Parity) (j : Fin 4) :
    boundaryRendered (.gate μ p) j =
      Tile.Construction.Family.F0DelayTagged.render (Tile.Construction.Family.F0DelayTagged.gateBase
          μ p, (1 : Fin 4)+j) := rfl

end Tile.Construction.Passes.Delay.DepositRepairLabels



end

-- source: Tile.Construction.Passes.Delay.DepositProbeTailBoundary
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositProbeTailBoundary

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

attribute [local irreducible] Tile.Construction.Labels.Inventory.r5Inventory
    Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

theorem frozen_eq_frame (s : String) (j : Fin 4) :
    Tile.Construction.Frames.Frozen.label j s = Tile.Construction.Labels.SourceSpell.frame s j :=
        rfl

end Tile.Construction.Passes.Delay.DepositProbeTailBoundary



end

-- source: Tile.Construction.Passes.Tdn.StructJ
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdn.StructJ

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Tdn.Core (Pass)

open Tile.Construction.Passes.Tdm.North (sourceStartY sourceStoreY storeX northRunCount returnPoints toward northShift point)

open Tile.Construction.Passes.Tdn.Station (northBefore northAfter returnBefore returnAfter returnX outerShift)

open Tile.Construction.Passes.Lift.Lift1J (LL relabel relabelMove tile2L setFaceL MoveL readerTileL startTileL guideTileL forkTileL guidePieceL)

section Mirror

end Mirror

section Source

open Tile.Construction.Passes.Tdn.Station (localLab transitionLab bridgeLab)

theorem relabel_tile2N (g : LL → String) (d₁ : Direction 3) (g₁ : LL) (d₂ : Direction 3)
    (g₂ : LL) :
    relabel g (tile2L d₁ g₁ d₂ g₂) = Tile.Construction.Passes.Tdm.North.tile2 d₁ (g g₁) d₂
        (g g₂) := by
  funext e
  simp only [relabel, tile2L, Tile.Construction.Passes.Tdm.North.tile2]
  split_ifs <;> rfl

theorem relabel_tile3N (g : LL → String) (d₁ : Direction 3) (g₁ : LL) (d₂ : Direction 3)
    (g₂ : LL) (d₃ : Direction 3) (g₃ : LL) :
    relabel g (tile3L d₁ g₁ d₂ g₂ d₃ g₃) =
      Tile.Construction.Passes.Tdm.North.tile3 d₁ (g g₁) d₂ (g g₂) d₃ (g g₃) := by
  funext e
  simp only [relabel, tile3L, Tile.Construction.Passes.Tdm.North.tile3]
  split_ifs <;> rfl

theorem relabel_setFace (g : LL → String) (t : PhysicalTile 3 LL) (d : Direction 3)
    (o : Option LL) :
    relabel g (setFaceL t d o) = Tile.Construction.Family.F0Tdm.withFace (relabel g t) d
        (o.map g) := by
  funext e
  simp only [relabel, setFaceL, Tile.Construction.Family.F0Tdm.withFace]
  split_ifs <;> rfl

theorem reader_eq (j : Pass) (p b : Bool) :
    Tile.Construction.Passes.Tdn.Station.reader j p b =
        (readerN b).map (relabelMove (spellN j p b)) := by
  cases b <;>
    simp [Tile.Construction.Passes.Tdn.Station.reader, readerN, relabelMove, relabel_tile2N,
        relabel_tile3N,
      spellN, spellBase, Tile.Construction.Passes.Tdn.Station.sa] <;> rfl

theorem store_eq (j : Pass) (p b : Bool) :
    Tile.Construction.Passes.Tdn.Station.store j p b =
        (storeN p b).map (relabelMove (spellN j p b)) := by
  cases p <;>
    simp [Tile.Construction.Passes.Tdn.Station.store, storeN, relabelMove, relabel_tile2N,
      spellN, spellBase, Tile.Construction.Passes.Tdn.Station.sa,
          Tile.Construction.Passes.Lift.Lft1Spelling.storeEdgeSpell,
      Function.comp_def] <;> rfl

theorem returning_eq (j : Pass) (p b : Bool) :
    Tile.Construction.Passes.Tdn.Station.returning j p b =
        (returningN p b).map (relabelMove (spellN j p b)) := by
  simp only [Tile.Construction.Passes.Tdn.Station.returning, returningN, List.map_map]
  congr 1
  funext i
  simp only [Function.comp_apply, relabelMove, Prod.mk.injEq, true_and]
  simp only [Tile.Construction.Passes.Tdn.Station.returnTile, returnTileN, relabel_tile2N]
  congr 1
  rw [apply_ite (spellN j p b)]
  rfl

theorem loTail_eq (j : Pass) (p : Bool) :
    Tile.Construction.Passes.Tdn.Station.loTail j p = (loTailN p).map
        (relabelMove (spellN j p false)) := by
  cases p <;> simp [Tile.Construction.Passes.Tdn.Station.loTail, loTailN, relabelMove,
      relabel_tile2N,
    spellN, spellBase] <;> rfl

/-- `lo` labels do not read the bit. -/
theorem loTail_eq' (j : Pass) (p b : Bool) :
    (loTailN p).map (relabelMove (spellN j p b)) =
      (loTailN p).map (relabelMove (spellN j p false)) := by
  cases p <;> simp [loTailN, relabelMove, relabel_tile2N, spellN, spellBase]

theorem rawNative_eq (j : Pass) (p b : Bool) :
    Tile.Construction.Passes.Tdn.Station.rawNative j p b =
        (rawNativeN p b).map (relabelMove (spellN j p b)) := by
  rw [Tile.Construction.Passes.Tdn.Station.rawNative, rawNativeN, reader_eq, store_eq, returning_eq,
    loTail_eq, ← loTail_eq' j p b]
  simp only [List.map_append]

theorem patchLo3_relabel (j : Pass) (p b : Bool) (q : Position 3) (t : PhysicalTile 3 LL) :
    Tile.Construction.Passes.Tdn.Station.patchLo3 j p q (relabel (spellN j p b) t) =
      relabel (spellN j p b) (patchLo3N q t) := by
  unfold Tile.Construction.Passes.Tdn.Station.patchLo3 patchLo3N
  split_ifs
  · rw [relabel_setFace, relabel_setFace]
    rfl
  · rfl

/-- A spelled north17 bridge face edit is the spelling of the local edit. -/
theorem withFace_bridge (j : Pass) (p b : Bool) (t : PhysicalTile 3 LL) (d : Direction 3)
    (k : Fin 2) (o : Bool) :
    Tile.Construction.Family.F0Tdm.withFace (relabel (spellN j p b) t) d
        (some (Tile.Construction.Passes.Tdn.Station.bridgeLab j p b k o)) =
      relabel (spellN j p b) (setFaceL t d (some (.bridge k o))) := by
  rw [relabel_setFace]
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem nativeStation_eq (j : Pass) (p b : Bool) :
    Tile.Construction.Passes.Tdn.Station.nativeStation j p b =
      (nativeStationN p b).map (relabelMove (spellN j p b)) := by
  rw [Tile.Construction.Passes.Tdn.Station.nativeStation, rawNative_eq, nativeStationN,
      List.flatMap_map,
    List.map_flatMap]
  congr 1
  funext m
  obtain ⟨q, t⟩ := m
  simp only [Function.comp_apply, relabelMove]
  split_ifs <;>
    simp [relabelMove, withFace_bridge, patchLo3_relabel,
        Tile.Construction.Passes.Tdn.Station.bridge0,
      Tile.Construction.Passes.Tdn.Station.bridge1, bridge0N, bridge1N, relabel_tile2N, spellN,
          spellBase] <;>
    rfl

set_option backward.isDefEq.respectTransparency false in
theorem outerBaseMove_relabel (j : Pass) (p b : Bool) (m : MoveL) :
    Tile.Construction.Passes.Tdn.Station.outerBaseMove j p b (relabelMove (spellN j p b) m) =
      relabelMove (spellN j p b) (outerBaseMoveN p b m) := by
  obtain ⟨q, t⟩ := m
  simp only [Tile.Construction.Passes.Tdn.Station.outerBaseMove, outerBaseMoveN, relabelMove]
  congr 1
  split_ifs <;> simp only [relabel_setFace] <;> rfl

theorem bridgeTile_relabel (j : Pass) (p b : Bool)
    (c : Tile.Construction.Passes.Tdn.Station.Crossing)
    (k : Fin 7) :
    relabel (spellN j p b) (bridgeTileN p b c k) = Tile.Construction.Passes.Tdn.Station.bridgeTile j
        p b c k := by
  cases c <;>
    simp only [bridgeTileN, Tile.Construction.Passes.Tdn.Station.bridgeTile,
        Tile.Construction.Passes.Tdn.Station.crossed] <;>
    split_ifs <;>
    simp only [shearBridgeTileN, Tile.Construction.Passes.Tdn.Station.shearBridgeTile,
        relabel_tile2N] <;> rfl

theorem orderedStation_eq (j : Pass) (p b : Bool) :
    srcOrderedStation j p b = (orderedStationN p b).map (relabelMove (spellN j p b)) := by
  rw [srcOrderedStation, nativeStation_eq, orderedStationN, List.flatMap_map, List.map_flatMap]
  congr 1
  funext m
  simp only [Function.comp_apply, outerBaseMove_relabel]
  have hpos : (relabelMove (spellN j p b) m).1 = m.1 := rfl
  rw [hpos]
  split_ifs <;>
    simp [srcNorthBridgeMoves, srcReturnBridgeMoves, northBridgeMovesN, returnBridgeMovesN,
      List.map_ofFn, Function.comp_def, relabelMove, bridgeTile_relabel]

theorem guide_eq (j : Pass) (p b : Bool) :
    srcGuide j p = guidePieceL.map (relabelMove (spellN j p b)) := by
  simp only [srcGuide, guidePieceL, List.map_map]
  congr 1
  funext i
  simp only [Function.comp_apply, relabelMove, Prod.mk.injEq]
  refine ⟨rfl, ?_⟩
  funext e
  simp only [GlueLift.liftTile_apply, Tile.Construction.Passes.Tdm.GuideFamily.baseTile, relabel,
      guideTileL]
  split_ifs
  · simp only [Option.map_some, Tile.Construction.Passes.Tdm.GuideFamily.inputPort,
      Tile.Construction.Passes.Lift.Lft1Guide.incoming]
    split_ifs <;> rfl
  · simp only [Option.map_some, Tile.Construction.Passes.Tdm.GuideFamily.outputPort,
      Tile.Construction.Passes.Lift.Lft1Guide.outgoing]
    split_ifs <;> rfl
  · rfl

theorem fork_eq (j : Pass) (p b : Bool) :
    Tile.Construction.Passes.Tdn.GuideFork.forkTile j p = relabel (spellN j p b) forkTileL := by
  funext e
  simp only [Tile.Construction.Passes.Tdn.GuideFork.forkTile,
      Tile.Construction.Passes.Tdm.North.tile3, relabel, forkTileL]
  split_ifs <;> rfl

/-- **The positioned source station is the local station spelled**: for every
pass `j`, parity `p` and bit `b`. -/
theorem srcStation_eq (j : Pass) (p b : Bool) :
    srcStation j p b = (stationN p b).map (relabelMove (spellN j p b)) := by
  rw [srcStation, stationN, orderedStation_eq, guide_eq j p b, fork_eq j p b]
  simp [List.map_append, relabelMove]

end Source

open Tile.Construction.Passes.Out.BtermLiftJ (dirs mem_dirs mv dv P)

open Tile.Construction.Passes.Lift.Lift1J (Ent P3 dirTo annotate parentC inLab isPriv isCur isNxt guideInDir dirF loTileL recvF tileEqB allLab inOK faceOK readGuardC exitGuardC exitCell exitDir exitLab stepOK stationCk privLabs FaceF tileEqB_sound guardSet)

open Tile.Construction.Passes.Out.BtermLiftJ (GoodStep GoodRoute)

section Joint

variable {L' : Type} [DecidableEq L']

end Joint

section Driver

open Tile.Construction.Passes.Driver (Driver)

variable {L' : Type} [DecidableEq L']

end Driver

open Tile.Construction.Passes.Lift.Lift1J (P_P3 annotate_map relabel_relabel)

theorem spellG_tag (j : Pass) (p b : Bool) (l : LL) : spellG (tag j p b l) = spellN j p b l := by
  cases l with
  | lo nxt n => cases nxt <;> rfl
  | guide g => cases g <;> rfl
  | _ => rfl

theorem spellG_comp_tag (j : Pass) (p b : Bool) : spellG ∘ tag j p b = spellN j p b :=
  funext (spellG_tag j p b)

theorem entsN_map (p b : Bool) :
    (entsN p b).map (fun en => (P en.c, en.t)) = stationN p b := annotate_map _ _

/-- **The driver's stations are the structural source stations**: with the
source spelling, the template of station `b` is `srcStation j p b` translated
by `v`. -/
theorem template_source (j : Pass) (p : Bool) (v : Position 3) (b : Bool) :
    (tdnDriverS (relabel spellG) j p v).template () b =
      (srcStation j p b).map (translateMove v) := by
  rw [srcStation_eq, ← entsN_map]
  simp only [tdnDriverS, List.map_map]
  congr 1
  funext en
  simp [relabelMove, relabel_relabel, spellG_comp_tag]

open Tile.Construction.Native.KeyParams (keySourceCell)

theorem keyEnt_ff : keyEntB false false = true := by decide +kernel

theorem keyEnt_ft : keyEntB false true = true := by decide +kernel

theorem keyEnt_tf : keyEntB true false = true := by decide +kernel

theorem keyEnt_tt : keyEntB true true = true := by decide +kernel

/-- **The key is an entry of the checked station**, at its literal cell. -/
theorem key_ent (p β : Bool) :
    ∃ en ∈ entsN p β, en.c = (2, if β then 17 else 19, -7) ∧ en.t = keyL p := by
  have h : keyEntB p β = true := by
    cases p <;> cases β
    · exact keyEnt_ff
    · exact keyEnt_ft
    · exact keyEnt_tf
    · exact keyEnt_tt
  obtain ⟨en, hen, hc⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, beq_iff_eq] at hc
  exact ⟨en, hen, hc.1, tileEqB_sound hc.2⟩

theorem P_keyCell (β : Bool) :
    P (2, if β then 17 else 19, -7) = keySourceCell β := by
  funext i
  fin_cases i <;> cases β <;> rfl

/-- **The literal key move is a move of the driver's station template.** -/
theorem key_mem_template {L' : Type} [DecidableEq L'] (F : PhysicalTile 3 GLab → PhysicalTile 3 L')
    (j : Pass) (p : Bool) (v : Position 3) (β : Bool) :
    translateMove v (keySourceCell β, F (relabel (tag j p β) (keyL p))) ∈
      (tdnDriverS F j p v).template () β := by
  obtain ⟨en, hen, hc, ht⟩ := key_ent p β
  simp only [tdnDriverS, List.map_map, List.mem_map, Function.comp_apply]
  exact ⟨en, hen, by rw [hc, ht, P_keyCell]⟩

end Tile.Construction.Passes.Tdn.StructJ



end

-- source: Tile.Construction.Passes.Tdn.RouteJ
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdn.RouteJ

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Tdn.Core (Pass)

open Tile.Construction.Passes.Lift.Lift1J (Pt relabel relabelMove)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR serialTileR serialPieceR tailPieceR tailForkTileR lowerPieceR westTileR westPieceR middleForkTileR headPieceR MoveR setFaceR)

section Shear

end Shear

section LocalCheck

open Tile.Construction.Passes.Out.BtermLiftJ (dirs mem_dirs mv dv P)

open Tile.Construction.Passes.Lift.Lift1J (P3 dirTo P_P3)

end LocalCheck

section RouteRef

open Tile.Construction.Passes.Out.BtermLiftJ (dirs mem_dirs)

open Tile.Construction.Passes.Lift.Lift1J (tileEqB)

end RouteRef

section BlockGood

open Tile.Construction.Passes.Out.BtermLiftJ (dirs mem_dirs mv P blk GoodRoute GoodStep)

variable {L' : Type} [DecidableEq L']

end BlockGood

section Assemble

attribute [local irreducible] eT eLo eW eH luE TR LoR WR HR

open Tile.Construction.Passes.Out.BtermLiftJ (P blk GoodRoute)

variable {L' : Type} [DecidableEq L']

theorem sh32_zero : sh32 0 = 0 := by simp [sh32]

section Generic

variable (S : System 3 L') (M : PhysicalTile 3 LR → PhysicalTile 3 L')
  (lo : Bool → List EntR) (w h : List EntR) (lu : EntR) (n : ℕ)
  (hLo : ∀ f s, GoodRoute S (BR n) (P ((31, 8, 5) + s))
    ((lo f).map (mvS M s) ++ [mvS M s (headE w)]))
  (hWc : ∀ m : ℕ, 1 ≤ m → m < n → GoodRoute S (BR n) (P ((30, 8, 5) + sh32 (m : ℤ)))
    (w.map (mvS M (sh32 (m : ℤ))) ++ [mvS M (sh32 ((m : ℤ) - 1)) (headE (lo false))]))
  (hWl : GoodRoute S (BR n) (P ((30, 8, 5) + sh32 0))
      (w.map (mvS M (sh32 0)) ++ [mvS M (sh32 0) (headE h)]))
  (hH : GoodRoute S (BR n) (P ((-1, 8, 5) + sh32 0))
      (h.map (mvS M (sh32 0)) ++ [mvS M (sh32 0) lu]))
  (eLo : ∀ f, (lo f).getLast?.map EntR.c = some (30, 8, 5))
  (eWl : w.getLast?.map EntR.c = some (-1, 8, 5))
  (nW : w ≠ []) (nH : h ≠ []) (nLo : ∀ f, lo f ≠ [])

include hLo hWc hWl hH eLo eWl nW nH nLo

end Generic

end Assemble

section Geometry

open Tile.Construction.Passes.Out.BtermLiftJ (P)

attribute [local irreducible] cT cS cH

end Geometry

section RouteJ

open Tile.Construction.Passes.Out.BtermLiftJ (P)

variable {L' : Type} [DecidableEq L']

end RouteJ

section Roles

open Tile.Construction.Passes.Delay.StructuralRouteGeometry (tailPoints lowerPoints headPoints)

open Tile.Construction.Passes.Tdm.RouteOrder (tailRoles lowerFirstRoles lowerMiddleRoles westRoles headRoles firstBlock middleBlock routeRoleOrder expandRole shearedRoleOrder)

open Tile.Construction.Passes.Tdm.RouteFamily (Role)

open Tile.Construction.Passes.Tdm.RouteShear (ShearedRole Crossing)

open Tile.Construction.Passes.Out.BtermLiftJ (dirs mem_dirs)

theorem tileEqR_sound {t t' : PhysicalTile 3 LR} (h : tileEqR t t' = true) : t = t' := by
  funext e
  have := (List.all_eq_true.mp h) e (mem_dirs e)
  simpa using this

end Roles

section HeadCells

open Tile.Construction.Native.KeyParams (markerIdx)

open Tile.Construction.Native.KeyData (gateIdx)

theorem markerB_true : markerB = true := by decide +kernel

theorem gateB_true : gateB = true := by decide +kernel

/-- **The head marker (head role 33) is an entry of the head block** at the
local cell `(-1, 25, -3)`. -/
theorem marker_ent : ∃ en ∈ eH, en.c = (-1, 25, -3) ∧
    en.t = roleTileL (.base (.head markerIdx)) := by
  obtain ⟨en, hen, h⟩ := List.any_eq_true.mp markerB_true
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨en, hen, h.1, tileEqR_sound h.2⟩

/-- **The gate (the last head role) is the last entry of the head block**, at
the local cell `(-1, 18, -7)`. -/
theorem gate_ent : ∃ en, eH.getLast? = some en ∧ en.c = (-1, 18, -7) ∧
    en.t = roleTileL (.base (.head gateIdx)) := by
  have h := gateB_true
  unfold gateB at h
  cases hl : eH.getLast? with
  | none => rw [hl] at h; exact absurd h (by simp)
  | some en =>
    rw [hl] at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨en, rfl, h.1, tileEqR_sound h.2⟩

end HeadCells

section RouteRoles

open Tile.Construction.Passes.Tdm.RouteOrder (shearedRoleOrder)

variable {L' : Type} [DecidableEq L']

end RouteRoles

section Frame

open Tile.Construction.Family.FamNativeIntake (AffineFrame)

open Tile.Construction.Passes.Tdn.StructJ (GLab tag entsN tdnDriverS globSys t0Tile exitTile)

open Tile.Construction.Passes.Out.BtermLiftJ (P)

open Tile.Construction.Passes.Driver (Driver)

open Tile.Construction.Passes.Choice (mapMoveR)

variable {L' : Type} [DecidableEq L'] {U : System 3 L'}

end Frame

end Tile.Construction.Passes.Tdn.RouteJ



end

-- source: Tile.Construction.Passes.Delay.DepositTravelBoundary
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositTravelBoundary

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.DepositProbeTailBoundary

attribute [local irreducible] Tile.Construction.Travel.TrvControl.row
    Tile.Construction.Travel.TrvControl.stateName
  Tile.Construction.Travel.TrvControl.sourceStateName Tile.Construction.Travel.TrvControl.written
      Tile.Construction.Travel.TrvControl.step
  Tile.Construction.Travel.TrvSpelling.sourceStateName
      Tile.Construction.Travel.TrvSpelling.transitionTuple

theorem plain_frame_tile (j : Fin 4) (t : PhysicalTile 3 String) :
    GlueLift.liftTile Tile.Construction.Family.F0TaggedCore.render
      ((Tile.Construction.Family.FrameAction.standard String).rotateTile j
        (GlueLift.liftTile (Tile.Construction.Family.FrameAction.tag0 String) t)) =
            Tile.Construction.Frames.Frozen.tile j t := by
  rw [Tile.Construction.Family.FrameAction.standard_rotateTile_tag0]
  funext e
  simp only [GlueLift.liftTile_apply,Option.map_map,Tile.Construction.Frames.Frozen.tile_apply]
  congr 1
  funext s
  change Tile.Construction.Family.F0DelayTagged.render (s,j) =
      Tile.Construction.Frames.Frozen.label j s
  rw [render_eq_frame,frozen_eq_frame]

open Tile.Construction.Travel.TrvSpelling Tile.Construction.Travel.TrvReader

open Tile.Construction.Travel.TrvStore

open Tile.Construction.Travel.TrvReturn Tile.Construction.Travel.TrvGuide

open Tile.Construction.Travel.TrvStation

open Tile.Construction.Passes.Delay.DepositPrefixForeign

open Tile.Construction.Travel.TrvRoute

end Tile.Construction.Passes.Delay.DepositTravelBoundary



end

-- source: Tile.Construction.Passes.Delay.DepositRepairContacts
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositRepairContacts

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.DepositProbeTailBoundary

open Tile.Construction.Passes.Delay.DepositRepairStock

open Tile.Construction.Passes.Delay.DepositRepairInternal

open Tile.Construction.Passes.Delay.DepositFBoundary

open Tile.Construction.Passes.Fan.StructuralGuide (Pt toward)

open Tile.Construction.Passes.Delay.StructuralRoutePrefix (point prior)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock

attribute [local irreducible] Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam E N
    starInventory

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

/-- The final two source points determine the incoming face without
searching a rendered path. -/
theorem last_geometry (a : Params) (pre : List Pt) (u v : Pt)
    (hx : newPoints a = pre ++ [u,v]) :
    point (newPoints a) (lastIndex a) = v ∧
    prior (newPoints a) Tile.Construction.Passes.Delay.DepositRepairGeometry.producer
        (lastIndex a) = u := by
  have hlen : (newPoints a).length = pre.length+2 := by simp [hx]
  have hi : (lastIndex a).val = pre.length+1 := by dsimp [lastIndex]; omega
  constructor
  · simp [point,hx,hi,List.getElem_append]
  · simp [prior,point,hx,hi,List.getElem_append]

/-- The final declared boundary output survives the serial input priority. -/
theorem newTile_last_output (a : Params) (j : Fin 4) (d : Direction 3)
    (l : Tile.Construction.Passes.Delay.Core.Label)
    (hf : Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixFinal a.1 a.2.1 (key a) =
        some (d,l))
    (hne : newInputFace a (lastIndex a) ≠ d) :
    newTile a j (lastIndex a) ((Tile.Construction.Family.FrameAction.standard String).rotDir j d) =
      some (Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered l j) := by
  have hlast : ¬ (lastIndex a).val+1 < (newPoints a).length := by
    dsimp [lastIndex]
    omega
  have hraw : newTaggedTile a (lastIndex a) d =
      some (Tile.Construction.Family.F0DelayTagged.taggedSpell l) := by
    simp only [newTaggedTile,serialPort,if_neg hne.symm,newOutput,dif_neg hlast,
      hf,Option.map_some,ite_true]
  rw [newTile,renderTile_face]
  simp only [Equiv.symm_apply_apply,hraw,Option.map_some]
  rfl

theorem final_last_geometry (a : Params) (ph : Nat)
    (hk : key a = .deposit ph true false true) :
    point (newPoints a) (lastIndex a) =
        (45,Tile.Construction.Passes.Delay.StructuralRouteGeometry.depositOffset ph+4,0) ∧
    newInputFace a (lastIndex a) ≠ zp := by
  obtain ⟨pre,hpre⟩ := Tile.Construction.Passes.Delay.DepositRepairGeometry.final_suffix ph
  have hx : newPoints a = pre ++
      [(45,Tile.Construction.Passes.Delay.StructuralRouteGeometry.depositOffset ph+4,-1),
       (45,Tile.Construction.Passes.Delay.StructuralRouteGeometry.depositOffset ph+4,0)] := by
    simpa only [newPoints,hk] using hpre
  obtain ⟨hh,hp⟩ := last_geometry a pre _ _ hx
  refine ⟨hh,?_⟩
  rw [newInputFace,hh,hp]
  exact Tile.Construction.Passes.Delay.DepositRepairGeometry.final_boundary_faces_distinct ph

theorem frame_zp (j : Fin 4) : (Tile.Construction.Family.FrameAction.standard String).rotDir j zp =
    zp := by
  change QuarterTurn.rotateDirection (Tile.Construction.Native.QT.rhoPow j.val) zp = zp
  generalize Tile.Construction.Native.QT.rhoPow j.val = q
  cases q <;> rfl

end Tile.Construction.Passes.Delay.DepositRepairContacts



end

-- source: Tile.Construction.Passes.Out.OutgoingSource
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Out.OutgoingSource

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

theorem plainTile_eq (j : Fin 4) (t : PhysicalTile 3 String) :
    plainTile j t = Tile.Construction.Frames.Frozen.tile j t :=
  Tile.Construction.Passes.Delay.DepositTravelBoundary.plain_frame_tile j t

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

theorem delayBounded_of_not_delay {ctx : RunContext}
    (h : ∀ run : DelayRun, ctx.kind ≠ .delay run) : DelayBounded ctx :=
  fun run hk _ => absurd hk (h run)

/-- A generation-zero DELAY entry is bounded. -/
theorem delayBounded_entry (word : WordVersion) (run : DelayRun) (h0 : run.generation = 0) :
    DelayBounded ⟨word, .delay run⟩ := by
  intro run' hk _
  cases hk
  rw [h0]
  exact Nat.zero_le _

/-- The DELAY handoff to the next generation keeps the bound. -/
theorem delayBounded_next (run : DelayRun)
    (hlt : Stoppable run.original.bits → run.generation < lastGeneration run.original.bits) :
    DelayBounded ⟨run.next.word, .delay run.next⟩ := by
  intro run' hk hw
  cases hk
  exact hlt hw

/-- Every handoff target context is DELAY-bounded when the source is. -/
theorem delayBounded_handoff {piece : SourcePiece} {frame frame' : NativeFrame}
    {ctx : RunContext}
    (hpiece : DelayBounded piece.context)
    (h : piece.handoff frame = some (.outgoing ctx frame')) : DelayBounded ctx := by
  cases piece with
  | bterm word side odd exit =>
      simp only [SourcePiece.handoff, Option.some.injEq, HandoffTarget.outgoing.injEq] at h
      obtain ⟨rfl, -⟩ := h
      exact delayBounded_of_not_delay (fun _ hk => by cases hk)
  | lift1 word p key live =>
      simp only [SourcePiece.handoff, Option.some.injEq, HandoffTarget.outgoing.injEq] at h
      obtain ⟨rfl, -⟩ := h
      exact delayBounded_of_not_delay (fun _ hk => by cases hk)
  | copy word p pass mode =>
      simp only [SourcePiece.handoff] at h
      split_ifs at h <;>
      · simp only [Option.some.injEq, HandoffTarget.outgoing.injEq] at h
        obtain ⟨rfl, -⟩ := h
        exact delayBounded_of_not_delay (fun _ hk => by cases hk)
  | travelRoute word p mode key live =>
      simp only [SourcePiece.handoff, travelReceiver, Option.some.injEq] at h
      split at h
      · simp only [HandoffTarget.outgoing.injEq] at h
        obtain ⟨rfl, -⟩ := h
        exact delayBounded_of_not_delay (fun _ hk => by cases hk)
      · simp only [HandoffTarget.outgoing.injEq] at h
        obtain ⟨rfl, -⟩ := h
        exact delayBounded_entry _ _ rfl
      · simp only [HandoffTarget.outgoing.injEq] at h
        obtain ⟨rfl, -⟩ := h
        exact delayBounded_of_not_delay (fun _ hk => by cases hk)
      · simp only [HandoffTarget.outgoing.injEq] at h
        obtain ⟨rfl, -⟩ := h
        exact delayBounded_of_not_delay (fun _ hk => by cases hk)
  | delayIdle run phase key =>
      simp only [SourcePiece.handoff, Option.some.injEq, HandoffTarget.outgoing.injEq] at h
      obtain ⟨rfl, -⟩ := h
      exact delayBounded_next run (fun hw => lt_of_idle run hw (hpiece run rfl hw) key)
  | delayTail run deposit continuing =>
      simp only [SourcePiece.handoff, Option.some.injEq, HandoffTarget.outgoing.injEq] at h
      obtain ⟨rfl, -⟩ := h
      exact delayBounded_next run
        (fun hw => lt_of_continuing run hw (hpiece run rfl hw) continuing)
  | delayNew run deposit =>
      simp only [SourcePiece.handoff] at h
      split at h
      · simp only [Option.some.injEq, HandoffTarget.outgoing.injEq] at h
        obtain ⟨rfl, -⟩ := h
        exact delayBounded_of_not_delay (fun _ hk => by cases hk)
      · cases h
  | tdmRoute word pass mode p =>
      simp only [SourcePiece.handoff] at h
      split_ifs at h
      · simp only [Option.some.injEq, HandoffTarget.outgoing.injEq] at h
        obtain ⟨rfl, -⟩ := h
        exact delayBounded_of_not_delay (fun _ hk => by cases hk)
      · simp only [Option.some.injEq, HandoffTarget.outgoing.injEq] at h
        obtain ⟨rfl, -⟩ := h
        exact delayBounded_entry _ _ rfl
  | tdnRoute word pass p =>
      simp only [SourcePiece.handoff] at h
      split_ifs at h
      · simp only [Option.some.injEq, HandoffTarget.outgoing.injEq] at h
        obtain ⟨rfl, -⟩ := h
        exact delayBounded_of_not_delay (fun _ hk => by cases hk)
      · cases h
  | outStation | outExtra | travelStation | delayStation | tdmStation | tdnStation =>
      simp [SourcePiece.handoff] at h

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

/-- The TRAVEL header state writes the bit it reads. -/
theorem travel_output_head (mode : Tile.Construction.Travel.TrvKey.Mode) (b : Bool)
    (w : List Bool) :
    (Engine.output (.travel mode) (b :: w)).head? = some b := by
  simp only [Engine.output, bitRun, Engine.delta, Engine.initial, List.head?_cons]
  cases mode <;> cases b <;> rfl

theorem stoppable_travel_output (mode : Tile.Construction.Travel.TrvKey.Mode) {w : List Bool}
    (hw : Stoppable w) : Stoppable (Engine.output (.travel mode) w) := by
  obtain ⟨hh, hl⟩ := hw
  match w, hh with
  | b :: w', hh =>
    simp only [List.head?_cons, Option.some.injEq] at hh
    subst hh
    exact ⟨travel_output_head mode true w', by rw [output_length]; exact hl⟩

end Tile.Construction.Passes.Delay.Generation



end

-- source: Tile.Construction.Passes.Lift.PassCells
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.PassCells

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (pos)

open Tile.Construction.Passes.Fan.StructuralGuide (Pt polyline axisSegment)

theorem shearGo_mem :
    ∀ (xs : List Tile.Construction.Passes.Lift.Lft1Shear.Move)
        (oldPrev shiftedPrev : Tile.Construction.Passes.Lift.Lft1Shear.Move),
      shiftedPrev.1 ∈ (Tile.Construction.Passes.Lift.Lft1Shear.shearGo oldPrev shiftedPrev xs).map
          Prod.fst ∧
      ∀ m ∈ xs, (Tile.Construction.Passes.Lift.Lft1Shear.shifted m).1 ∈
        (Tile.Construction.Passes.Lift.Lft1Shear.shearGo oldPrev shiftedPrev xs).map Prod.fst := by
  intro xs
  induction xs with
  | nil => intro oldPrev shiftedPrev; simp [Tile.Construction.Passes.Lift.Lft1Shear.shearGo]
  | cons cur rest ih =>
    intro oldPrev shiftedPrev
    unfold Tile.Construction.Passes.Lift.Lft1Shear.shearGo
    split_ifs
    · obtain ⟨h1, h2⟩ := ih cur (Tile.Construction.Passes.Lift.Lft1Shear.afterBridge
        (Tile.Construction.Passes.Lift.Lft1Shear.shifted cur)
        (Tile.Construction.Passes.Lift.Lft1Shear.crossedGlue oldPrev true) true)
      refine ⟨by simp [Tile.Construction.Passes.Lift.Lft1Shear.beforeBridge], ?_⟩
      intro m hm
      rcases List.mem_cons.mp hm with rfl | hm
      · have h : (Tile.Construction.Passes.Lift.Lft1Shear.shifted m).1 ∈
          (Tile.Construction.Passes.Lift.Lft1Shear.shearGo m
            (Tile.Construction.Passes.Lift.Lft1Shear.afterBridge
                (Tile.Construction.Passes.Lift.Lft1Shear.shifted m)
              (Tile.Construction.Passes.Lift.Lft1Shear.crossedGlue oldPrev true) true) rest).map
                  Prod.fst := by
          simpa only [Tile.Construction.Passes.Lift.Lft1Shear.afterBridge] using h1
        simp only [List.map_cons, List.map_append, List.mem_cons, List.mem_append]
        first | exact h | exact Or.inr h | exact Or.inr (Or.inr h)
      · have h := h2 m hm
        simp only [List.map_cons, List.map_append, List.mem_cons, List.mem_append]
        first | exact h | exact Or.inr h | exact Or.inr (Or.inr h)
    · obtain ⟨h1, h2⟩ := ih cur (Tile.Construction.Passes.Lift.Lft1Shear.afterBridge
        (Tile.Construction.Passes.Lift.Lft1Shear.shifted cur)
        (Tile.Construction.Passes.Lift.Lft1Shear.crossedGlue oldPrev false) false)
      refine ⟨by simp [Tile.Construction.Passes.Lift.Lft1Shear.beforeBridge], ?_⟩
      intro m hm
      rcases List.mem_cons.mp hm with rfl | hm
      · have h : (Tile.Construction.Passes.Lift.Lft1Shear.shifted m).1 ∈
          (Tile.Construction.Passes.Lift.Lft1Shear.shearGo m
            (Tile.Construction.Passes.Lift.Lft1Shear.afterBridge
                (Tile.Construction.Passes.Lift.Lft1Shear.shifted m)
              (Tile.Construction.Passes.Lift.Lft1Shear.crossedGlue oldPrev false) false) rest).map
                  Prod.fst := by
          simpa only [Tile.Construction.Passes.Lift.Lft1Shear.afterBridge] using h1
        simp only [List.map_cons, List.map_append, List.mem_cons, List.mem_append]
        first | exact h | exact Or.inr h | exact Or.inr (Or.inr h)
      · have h := h2 m hm
        simp only [List.map_cons, List.map_append, List.mem_cons, List.mem_append]
        first | exact h | exact Or.inr h | exact Or.inr (Or.inr h)
    · obtain ⟨h1, h2⟩ := ih cur (Tile.Construction.Passes.Lift.Lft1Shear.shifted cur)
      refine ⟨by simp, ?_⟩
      intro m hm
      rcases List.mem_cons.mp hm with rfl | hm
      · simp only [List.map_cons, List.mem_cons]
        exact Or.inr h1
      · simp only [List.map_cons, List.mem_cons]
        exact Or.inr (h2 m hm)

theorem shifted_mem_shearMoves (xs : List Tile.Construction.Passes.Lift.Lft1Shear.Move)
    (m : Tile.Construction.Passes.Lift.Lft1Shear.Move)
    (hm : m ∈ xs) :
    (Tile.Construction.Passes.Lift.Lft1Shear.shifted m).1 ∈
        (Tile.Construction.Passes.Lift.Lft1Shear.shearMoves xs).map Prod.fst := by
  cases xs with
  | nil => cases hm
  | cons first rest =>
    obtain ⟨h1, h2⟩ := shearGo_mem rest first (Tile.Construction.Passes.Lift.Lft1Shear.shifted
                                                first)
    rcases List.mem_cons.mp hm with rfl | hm
    · exact h1
    · exact h2 m hm

/-- A cell at height at least 13 moves up by 7 in `z`. -/
theorem shifted_high (m : Tile.Construction.Passes.Lift.Lft1Shear.Move) (h : 13 ≤ m.1 1) :
    (Tile.Construction.Passes.Lift.Lft1Shear.shifted m).1 = pos (m.1 0) (m.1 1) (m.1 2 + 7) := by
  simp [Tile.Construction.Passes.Lift.Lft1Shear.shifted, h]

theorem mem_of_drop_one {α : Type} {q : α} (xs : List α)
    (member : q ∈ xs.drop 1) : q ∈ xs := by
  cases xs with
  | nil => exact member
  | cons a xs => exact List.mem_cons_of_mem a member

theorem polyline_drop_prefix (before : List Pt) (a : Pt) (rest : List Pt)
    (q : Pt) (member : q ∈ (polyline (a :: rest)).drop 1) :
    q ∈ (polyline (before ++ a :: rest)).drop 1 := by
  induction before with
  | nil => exact member
  | cons p before ih =>
    cases before with
    | nil =>
      change q ∈ axisSegment p a ++ (polyline (a :: rest)).drop 1
      exact List.mem_append_right _ ih
    | cons b bs =>
      change q ∈ axisSegment p b ++
        (polyline (b :: (bs ++ a :: rest))).drop 1
      exact List.mem_append_right _ ih

/-- A point of the axis segment of two consecutive corners is a polyline point. -/
theorem polyline_segment_member (before : List Pt) (a b : Pt)
    (after : List Pt) (q : Pt) (member : q ∈ axisSegment a b) :
    q ∈ polyline (before ++ a :: b :: after) := by
  have localMember : q ∈ (polyline (a :: b :: after)).drop 1 := by
    change q ∈ axisSegment a b ++ (polyline (b :: after)).drop 1
    exact List.mem_append_left _ member
  exact mem_of_drop_one _ (polyline_drop_prefix before a (b :: after) q localMember)

theorem x_endpoint_one (x y z : Int) : (x, y, z) ∈ axisSegment (x - 1, y, z) (x, y, z) := by
  have difference : x - (x - 1) = 1 := by omega
  simp [axisSegment, difference]

theorem x_endpoint_two (x y z : Int) : (x, y, z) ∈ axisSegment (x - 2, y, z) (x, y, z) := by
  have difference : x - (x - 2) = 2 := by omega
  simp [axisSegment, difference]
  exact ⟨1, le_refl _, by omega⟩

/-- The lower-path marker: `(x, y+18, 1)` on the first segment, `(x, y+19, 0)` otherwise. -/
theorem lower_marker_mem (x y : Int) (first : Bool) :
    (x, y + (if first then 18 else 19), (if first then (1 : Int) else 0)) ∈
      Tile.Construction.Passes.Delay.StructuralRouteGeometry.lowerPoints x y first := by
  unfold Tile.Construction.Passes.Delay.StructuralRouteGeometry.lowerPoints
      Tile.Construction.Passes.Delay.StructuralRouteGeometry.lowerCorners
  dsimp only
  have h := polyline_segment_member
    [(x,y+8,4), (x,y+9,4), (x-1,y+9,4), (x-1,y+9,9),
      (x-1,y + (if first then 18 else 19),9)]
    (x-1, y + (if first then 18 else 19), (if first then (1 : Int) else 0))
    (x, y + (if first then 18 else 19), (if first then (1 : Int) else 0))
    (if first then
      [(x+1,y + (if first then 18 else 19),(if first then (1 : Int) else 0)),
        (x+1,y + (if first then 18 else 19),-1),
        (x-1,y + (if first then 18 else 19),-1), (x-1,y+8,-1), (x-1,y+8,5)]
    else
      [(x,y + (if first then 18 else 19),-1), (x-1,y + (if first then 18 else 19),-1),
        (x-1,y+8,-1), (x-1,y+8,5)])
    _ (x_endpoint_one _ _ _)
  simpa using h

/-- The head stop `(x, y+25, 4)`. -/
theorem head_stop_mem (x y : Int) :
    (x, y + 25, (4 : Int)) ∈ Tile.Construction.Passes.Delay.StructuralRouteGeometry.headPoints x
        y := by
  unfold Tile.Construction.Passes.Delay.StructuralRouteGeometry.headPoints
      Tile.Construction.Passes.Delay.StructuralRouteGeometry.headCorners
  have h := polyline_segment_member
    [(x,y+8,6), (x-2,y+8,6), (x-2,y+8,11), (x-2,y+24,11), (x-2,y+24,4)]
    (x-2, y+25, 4) (x, y+25, 4)
    [(x+2,y+25,4), (x+2,y+25,-1), (x,y+25,-1), (x,y+18,-1), (x,y+18,0)]
    _ (x_endpoint_two _ _ _)
  simpa using h

theorem serial_mem (xs : List Pt) (producer : Pt) (incoming : String) (edge : Nat → String)
    (finalPort : Option (Direction 3 × String)) (q : Pt) (hq : q ∈ xs) :
    pos q.1 q.2.1 q.2.2 ∈
      (Tile.Construction.Passes.Lift.Lft1Route.serialPiece xs producer incoming edge finalPort).map
          Prod.fst := by
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hq
  unfold Tile.Construction.Passes.Lift.Lft1Route.serialPiece
  simp only [List.map_map, Function.comp_def]
  exact List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩

/-- Segment `c` of the LIFT₁ route carries the lower marker at `x = 32c+31`. -/
theorem route_marker_mem (p : Tile.Construction.Passes.Delay.Control.Parity)
    (k : Tile.Construction.Passes.Lift.Lft1Route.RouteKey)
    (n c : Nat) (hc : c < n) :
    pos (32 * (c : Int) + 31) (if decide (c + 1 = n) then 18 else 19)
        (if decide (c + 1 = n) then 1 else 0) ∈
      (Tile.Construction.Passes.Lift.Lft1Route.routePieceN p k n).map Prod.fst := by
  have hx : (32 * ((c + 1 : Nat) : Int) - 1) = 32 * (c : Int) + 31 := by push_cast; ring
  have h := lower_marker_mem (32 * (c : Int) + 31) 0 (decide (c + 1 = n))
  rw [zero_add] at h
  have hseg : pos (32 * (c : Int) + 31) (if decide (c + 1 = n) then 18 else 19)
      (if decide (c + 1 = n) then 1 else 0) ∈
      (Tile.Construction.Passes.Lift.Lft1Route.segmentPiece p k (decide (c + 1 = n)) (c + 1)).map
          Prod.fst := by
    unfold Tile.Construction.Passes.Lift.Lft1Route.segmentPiece
        Tile.Construction.Passes.Lift.Lft1Route.lowerPiece
    simp only [List.map_append]
    refine List.mem_append_left _ (List.mem_append_left _ ?_)
    rw [hx]
    exact serial_mem _ _ _ _ _ _ h
  unfold Tile.Construction.Passes.Lift.Lft1Route.routePieceN
  simp only [List.map_append]
  refine List.mem_append_left _ (List.mem_append_right _ ?_)
  rw [List.map_flatMap]
  exact List.mem_flatMap.mpr ⟨c, by simpa using hc, hseg⟩

/-- The LIFT₁ route head carries the stop `(-1,25,4)`. -/
theorem route_stop_mem (p : Tile.Construction.Passes.Delay.Control.Parity)
    (k : Tile.Construction.Passes.Lift.Lft1Route.RouteKey)
    (n : Nat) :
    pos (-1) 25 4 ∈ (Tile.Construction.Passes.Lift.Lft1Route.routePieceN p k n).map Prod.fst := by
  have h := head_stop_mem (-1) 0
  rw [zero_add] at h
  unfold Tile.Construction.Passes.Lift.Lft1Route.routePieceN
      Tile.Construction.Passes.Lift.Lft1Route.headPiece
  simp only [List.map_append]
  exact List.mem_append_right _ (serial_mem _ _ _ _ _ _ h)

/-- Every LIFT₁ station places its north-shifted store cell. -/
theorem store_cell_mem (p : Tile.Construction.Passes.Delay.Control.Parity)
    (s : Tile.Construction.Passes.Lift.Lft1Control.State)
    (b : Bool) :
    pos 2 (Tile.Construction.Passes.Delay.Store.sourceStoreY
        (Tile.Construction.Passes.Lift.Lft1Control.written s b) + 1) 0 ∈
      (Tile.Construction.Passes.Lift.Lft1Station.stationPiece p s b).map Prod.fst := by
  have raw : pos 2 (Tile.Construction.Passes.Delay.Store.sourceStoreY
      (Tile.Construction.Passes.Lift.Lft1Control.written s b)) 0 ∈
      (Tile.Construction.Passes.Lift.Lft1Store.rawStorePiece p s b).map Prod.fst := by
    cases p <;> simp [Tile.Construction.Passes.Lift.Lft1Store.rawStorePiece,
        Tile.Construction.Passes.Lift.Lft1Store.evenTerminal,
      Tile.Construction.Passes.Lift.Lft1Store.oddTerminal]
  obtain ⟨⟨q, t⟩, hm, hq⟩ := List.mem_map.mp raw
  have native : Tile.Construction.Passes.Lift.Lft1Station.northShift
      (Tile.Construction.Passes.Delay.Store.sourceStoreY
          (Tile.Construction.Passes.Lift.Lft1Control.written s b)) q ∈
      (Tile.Construction.Passes.Lift.Lft1Station.nativeStorePiece p s b).map Prod.fst := by
    unfold Tile.Construction.Passes.Lift.Lft1Station.nativeStorePiece
    rw [List.map_flatMap]
    refine List.mem_flatMap.mpr ⟨(q, t), hm, ?_⟩
    dsimp only
    split_ifs <;> simp
  have e : Tile.Construction.Passes.Lift.Lft1Station.northShift
      (Tile.Construction.Passes.Delay.Store.sourceStoreY
          (Tile.Construction.Passes.Lift.Lft1Control.written s b)) q =
      pos 2 (Tile.Construction.Passes.Delay.Store.sourceStoreY
          (Tile.Construction.Passes.Lift.Lft1Control.written s b) + 1) 0 := by
    dsimp only at hq
    subst hq
    funext d
    fin_cases d <;> simp [Tile.Construction.Passes.Lift.Lft1Station.northShift, pos]
  rw [e] at native
  unfold Tile.Construction.Passes.Lift.Lft1Station.stationPiece
      Tile.Construction.Passes.Lift.Lft1Station.nativeStationPiece
  simp only [List.map_append, List.mem_append]
  left; left; left; right
  exact native

end Tile.Construction.Passes.Lift.PassCells



end

-- source: Tile.Construction.Passes.Delay.FinalCells
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.FinalCells

open Tile.Construction.Passes.Fan.StructuralGuide (Pt polyline axisSegment)

open Tile.Construction.Passes.Delay.DepositRepairGeometry

open Tile.Construction.Passes.Delay.StructuralRouteGeometry (depositOffset)

/-- A point of the axis segment between two consecutive listed corners is on the polyline. -/
theorem seg_mem (L : List Pt) (k : Nat) (a b : Pt) (ha : L[k]? = some a) (hb : L[k+1]? = some b)
    (q : Pt) (h : q ∈ axisSegment a b) : q ∈ polyline L := by
  obtain ⟨hk0, ha'⟩ := List.getElem?_eq_some_iff.mp ha
  obtain ⟨hk1, hb'⟩ := List.getElem?_eq_some_iff.mp hb
  have e : L = L.take k ++ a :: b :: L.drop (k + 2) := by
    conv_lhs => rw [← List.take_append_drop k L]
    congr 1
    rw [List.drop_eq_getElem_cons hk0, List.drop_eq_getElem_cons hk1, ha', hb']
  rw [e]
  exact Tile.Construction.Passes.Lift.PassCells.polyline_segment_member _ a b _ q h

/-- A `z`-segment contains every height strictly after its start, up to its end. -/
theorem z_mem (x y za zb z : Int) (h : (za < z ∧ z ≤ zb) ∨ (zb ≤ z ∧ z < za)) :
    (x, y, z) ∈ axisSegment (x, y, za) (x, y, zb) := by
  unfold axisSegment
  simp only [sub_self, bne_self_eq_false, Bool.false_eq_true, if_false]
  rw [List.mem_map]
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hn : ((zb - za).natAbs : Int) = zb - za := Int.natAbs_of_nonneg (by omega)
    refine ⟨(z - za - 1).toNat, List.mem_range.mpr (by omega), ?_⟩
    have hp : 0 < zb - za := by omega
    simp only [hp, if_true, Prod.mk.injEq, true_and]
    omega
  · have hn : ((zb - za).natAbs : Int) = za - zb := by
      rw [← Int.natAbs_neg, Int.natAbs_of_nonneg (by omega)]
      ring
    refine ⟨(za - z - 1).toNat, List.mem_range.mpr (by omega), ?_⟩
    have hp : ¬ 0 < zb - za := by omega
    simp only [hp, if_false, Prod.mk.injEq, true_and]
    omega

/-- A `y`-segment contains every ordinate strictly after its start, up to its end. -/
theorem y_mem (x ya yb y z : Int) (h : (ya < y ∧ y ≤ yb) ∨ (yb ≤ y ∧ y < ya)) :
    (x, y, z) ∈ axisSegment (x, ya, z) (x, yb, z) := by
  have hne : yb - ya ≠ 0 := by omega
  unfold axisSegment
  simp only [sub_self, bne_self_eq_false, Bool.false_eq_true, if_false, bne_iff_ne, ne_eq, hne,
    not_false_eq_true, if_true]
  rw [List.mem_map]
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hn : ((yb - ya).natAbs : Int) = yb - ya := Int.natAbs_of_nonneg (by omega)
    refine ⟨(y - ya - 1).toNat, List.mem_range.mpr (by omega), ?_⟩
    have hp : 0 < yb - ya := by omega
    simp only [hp, if_true, Prod.mk.injEq, true_and, and_true]
    omega
  · have hn : ((yb - ya).natAbs : Int) = ya - yb := by
      rw [← Int.natAbs_neg, Int.natAbs_of_nonneg (by omega)]
      ring
    refine ⟨(ya - y - 1).toNat, List.mem_range.mpr (by omega), ?_⟩
    have hp : ¬ 0 < yb - ya := by omega
    simp only [hp, if_false, Prod.mk.injEq, true_and, and_true]
    omega

theorem points_eq (ph : Nat) (bit first final : Bool) :
    points ph bit first final = polyline (corners (depositOffset ph) bit first final) := by
  unfold points
  exact Tile.Construction.Passes.Delay.PrefixGeometry.polyline_cleanCorners _

/-- The deposited read guard. -/
theorem read_cell (ph : Nat) (bit first final : Bool) :
    ((44 + (if bit then 0 else 2) : Int), depositOffset ph + 1, (0 : Int)) ∈
      points ph bit first final := by
  rw [points_eq]
  generalize depositOffset ph = v
  cases first
  · exact seg_mem _ 6 (44 + (if bit then 0 else 2), v + 1, -2)
      (44 + (if bit then 0 else 2), v + 1, 3)
      (by cases final <;> cases bit <;> ((
                                            (simp [corners, repairedExcursionCorners,
                                                Tile.Construction.Passes.Delay.StructuralRouteGeometry.excursionCorners,
                                                    Tile.Construction.Passes.Delay.DepositRepairGeometry.translate] <;> omega)))) (by cases final <;> cases bit <;> ((
                                                                                           (simp [corners, repairedExcursionCorners,
                                                                                               Tile.Construction.Passes.Delay.StructuralRouteGeometry.excursionCorners,
                                                                                                   Tile.Construction.Passes.Delay.DepositRepairGeometry.translate] <;> omega))))
          _
      (z_mem _ _ (-2) 3 0 (by omega))
  · exact seg_mem _ 14 (44 + (if bit then 0 else 2), v + 1, -2)
      (44 + (if bit then 0 else 2), v + 1, 3)
      (by cases final <;> cases bit <;> ((
                                            (simp [corners, repairedExcursionCorners,
                                                Tile.Construction.Passes.Delay.StructuralRouteGeometry.excursionCorners,
                                                    Tile.Construction.Passes.Delay.DepositRepairGeometry.translate] <;> omega)))) (by cases final <;> cases bit <;> ((
                                                                                           (simp [corners, repairedExcursionCorners,
                                                                                               Tile.Construction.Passes.Delay.StructuralRouteGeometry.excursionCorners,
                                                                                                   Tile.Construction.Passes.Delay.DepositRepairGeometry.translate] <;> omega))))
          _
      (z_mem _ _ (-2) 3 0 (by omega))

/-- The non-final exit guard. -/
theorem exit_cell (ph : Nat) (bit first : Bool) :
    ((46 : Int), depositOffset ph + 4, (0 : Int)) ∈ points ph bit first false := by
  rw [points_eq]
  generalize depositOffset ph = v
  cases first
  · exact seg_mem _ 12 (46, v + 4, 1) (46, v + 4, -3)
      (by cases bit <;> ((
                            (simp [corners, repairedExcursionCorners,
                                Tile.Construction.Passes.Delay.StructuralRouteGeometry.excursionCorners,
                                    Tile.Construction.Passes.Delay.DepositRepairGeometry.translate] <;> omega)))) (by cases bit <;> ((
                                                           (simp [corners, repairedExcursionCorners,
                                                               Tile.Construction.Passes.Delay.StructuralRouteGeometry.excursionCorners,
                                                                   Tile.Construction.Passes.Delay.DepositRepairGeometry.translate] <;> omega)))) _
      (z_mem _ _ 1 (-3) 0 (by omega))
  · exact seg_mem _ 20 (46, v + 4, 1) (46, v + 4, -3)
      (by cases bit <;> ((
                            (simp [corners, repairedExcursionCorners,
                                Tile.Construction.Passes.Delay.StructuralRouteGeometry.excursionCorners,
                                    Tile.Construction.Passes.Delay.DepositRepairGeometry.translate] <;> omega)))) (by cases bit <;> ((
                                                           (simp [corners, repairedExcursionCorners,
                                                               Tile.Construction.Passes.Delay.StructuralRouteGeometry.excursionCorners,
                                                                   Tile.Construction.Passes.Delay.DepositRepairGeometry.translate] <;> omega)))) _
      (z_mem _ _ 1 (-3) 0 (by omega))

/-- The first deposit's cap guard. -/
theorem cap_cell (ph : Nat) (bit : Bool) :
    ((45 : Int), depositOffset ph - 28, (1 : Int)) ∈ points ph bit true false := by
  rw [points_eq]
  generalize depositOffset ph = v
  exact seg_mem _ 7 (45, v - 29, 1) (45, v - 28, 1)
    (by cases bit <;> ((
                          (simp [corners, repairedExcursionCorners,
                              Tile.Construction.Passes.Delay.StructuralRouteGeometry.excursionCorners,
                                  Tile.Construction.Passes.Delay.DepositRepairGeometry.translate] <;> omega)))) (by cases bit <;> ((
                                                         (simp [corners, repairedExcursionCorners,
                                                             Tile.Construction.Passes.Delay.StructuralRouteGeometry.excursionCorners,
                                                                 Tile.Construction.Passes.Delay.DepositRepairGeometry.translate] <;> omega)))) _
    (y_mem _ (v - 29) (v - 28) _ _ (by omega))

/-- The final deposit's stop guard. -/
theorem stop_cell (ph : Nat) (bit : Bool) :
    ((52 : Int), depositOffset ph + 4, (4 : Int)) ∈ points ph bit false true := by
  rw [points_eq]
  generalize depositOffset ph = v
  exact seg_mem _ 10 (52, v + 7, 4) (52, v + 4, 4)
    (by cases bit <;> ((
                          (simp [corners, repairedExcursionCorners,
                              Tile.Construction.Passes.Delay.StructuralRouteGeometry.excursionCorners,
                                  Tile.Construction.Passes.Delay.DepositRepairGeometry.translate] <;> omega)))) (by cases bit <;> ((
                                                         (simp [corners, repairedExcursionCorners,
                                                             Tile.Construction.Passes.Delay.StructuralRouteGeometry.excursionCorners,
                                                                 Tile.Construction.Passes.Delay.DepositRepairGeometry.translate] <;> omega)))) _
    (y_mem _ (v + 7) (v + 4) _ _ (by omega))

end Tile.Construction.Passes.Delay.FinalCells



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

/-- A list equality transports `get` at equal indices. -/
theorem get_congr_list {α : Type} {l l' : List α} (h : l = l') (i : Fin l.length)
    (j : Fin l'.length) (hij : i.val = j.val) : l.get i = l'.get j := by
  subst h
  exact congrArg _ (Fin.ext hij)

theorem shift_place (f : Tile.Construction.Passes.Out.OutgoingSource.NativeFrame)
    (v u : Position 3) :
    (f.shift v).place u = f.place (v + u) := by
  unfold Tile.Construction.Passes.Out.OutgoingSource.NativeFrame.shift
      Tile.Construction.Passes.Out.OutgoingSource.NativeFrame.place
  rw [QuarterTurn.rotatePosition_add]
  simp only [Position.translate]
  abel

end

end Tile.Construction.Tower.PredCell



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

theorem getElem_of_getLast? {α : Type} (l : List α) (i : Nat) (hi : i < l.length)
    (hlast : i + 1 = l.length) {m : α} (h : l.getLast? = some m) : l[i] = m := by
  rw [List.getLast?_eq_getElem?] at h
  have e : l.length - 1 = i := by omega
  rw [e, List.getElem?_eq_getElem hi] at h
  exact Option.some.inj h

theorem getLast?_append_of {α : Type} (l l' : List α) {m : α} (h : l'.getLast? = some m) :
    (l ++ l').getLast? = some m := by
  rw [List.getLast?_append, h]
  rfl

theorem frame_shift_place (f : NativeFrame) (a b : Position 3) :
    (f.shift a).place b = f.place (a + b) := by
  simp only [NativeFrame.shift, NativeFrame.place, Position.translate,
    QuarterTurn.rotatePosition_add]
  abel

/-- The last move of a TDN route is its gate at local `(-1,18,-7)`. -/
theorem tdnRoute_last (w : WordVersion) (pass : Fin 12) (p : Bool) (j : Fin 4) :
    ∃ t, ((SourcePiece.tdnRoute w pass p).moves j).getLast? = some (pos (-1) 18 (-7), t) := by
  obtain ⟨en, hen, hc, -⟩ := Tile.Construction.Passes.Tdn.RouteJ.gate_ent
  refine ⟨plainTile j ((GlueLift.liftTile (Tile.Construction.Passes.Tdn.RouteJ.spellT pass p))
      en.t), ?_⟩
  simp only [SourcePiece.moves, Tile.Construction.Passes.Tdn.RouteJ.routeBody, List.getLast?_map]
  rw [getLast?_append_of _ _ (getLast?_append_of _ _ (by rw [List.getLast?_map, hen]; rfl))]
  simp only [Option.map_some, Tile.Construction.Passes.Tdn.RouteJ.mvS, hc,
      Tile.Construction.Passes.Tdn.RouteJ.sh32_zero, add_zero]
  rfl

end

end Tile.Construction.Tower.PredSeams



end

-- source: Tile.Construction.Tower.BlockedOccupied
section

set_option autoImplicit false

namespace Tile.Construction.Tower.BlockedOccupied

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

open Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.PredCell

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

theorem mem_take_map {α β : Type} {l : List α} {g : α → β} {i : Nat} {q : β}
    (h : q ∈ (l.take i).map g) : ∃ (k : Nat) (hk : k < l.length), k < i ∧ g l[k] = q := by
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h
  obtain ⟨k, hk, rfl⟩ := List.mem_take_iff_getElem.mp ha
  exact ⟨k, by omega, by omega, rfl⟩

theorem take_map_mem {α β : Type} {l : List α} {g : α → β} {i k : Nat} (hk : k < l.length)
    (hki : k < i) : g l[k] ∈ (l.take i).map g :=
  List.mem_map.mpr ⟨l[k], List.mem_take_iff_getElem.mpr ⟨k, by omega, rfl⟩, rfl⟩

/-- One step of a prefix: a cell of the first `i+1` entries is among the first `i` or is
entry `i`. -/
theorem prefix_step {α β : Type} {l : List α} {g : α → β} {i : Nat} (hi : i < l.length) {q : β}
    (h : q ∈ (l.take (i+1)).map g) : q ∈ (l.take i).map g ∨ q = g l[i] := by
  obtain ⟨k, hk, hki, rfl⟩ := mem_take_map h
  rcases Nat.lt_or_ge k i with hlt | hge
  · exact Or.inl (take_map_mem hk hlt)
  · have : k = i := by omega
    subst this
    exact Or.inr rfl

theorem take_zero_map {α β : Type} {l : List α} {g : α → β} {q : β}
    (h : q ∈ (l.take 0).map g) : False := by
  simp at h

theorem pieces_step {l l' : List StringMove} {F F' : NativeFrame} {i j : Nat} (hi : i < l.length)
    (hj : j = i + 1) (htake : l'.take j = l.take (i+1)) (hF : F' = F) {q : Position 3}
    (h : q ∈ (l'.take j).map fun m => F'.place m.1) :
    q ∈ (l.take i).map (fun m => F.place m.1) ∨ q = F.place l[i].1 := by
  rw [htake, hF] at h
  exact prefix_step hi h

theorem dispatch_pending {parent child : Dispatch.Occurrence}
    (h : Dispatch.PendingRefinement parent child) :
    parent.frame = child.frame ∧ parent.source.moves.take (parent.index.val+1) =
      child.source.moves.take (parent.index.val+1) := by
  unfold Dispatch.PendingRefinement at h
  unfold Dispatch.Occurrence.frame
  split at h
  next root phase c before root' phase' c' after hp hc =>
    obtain ⟨hr, hph, -, -, -, -, ht⟩ := h
    refine ⟨?_, ht⟩
    rw [hp, hc]
    subst hr
    show root.phaseFrame phase.val = root.phaseFrame phase'.val
    rw [hph]
  · exact h.elim

theorem fanBranch_first {parent child : Dispatch.Occurrence} (h : Dispatch.FanBranch parent child) :
    child.index.val = 0 := by
  unfold Dispatch.FanBranch at h
  split at h
  · exact h.2.1
  · exact h.elim

theorem outgoingJoin_first {parent : Dispatch.Occurrence} {child : Occurrence}
    (h : Dispatch.OutgoingJoin parent child) : child.index.val = 0 := by
  unfold Dispatch.OutgoingJoin at h
  split at h
  · exact h.2.2.2.2.1
  · exact h.elim

theorem outgoing_pending {parent child : Occurrence} (h : PendingRefinement parent child) :
    (parent.source.moves parent.frame.turn).take (parent.index.val+1) =
      (child.source.moves child.frame.turn).take (parent.index.val+1) := by
  unfold PendingRefinement at h
  split at h
  · exact h.2.2.2.2.2.2.2
  · exact h.elim

theorem dispatch_prior_step {before after : Dispatch.Occurrence}
    (h : Dispatch.SourceSuccessor before after) {q : Position 3}
    (hq : q ∈ (AuthSource.dispatch (code := code) (hcode := hcode) (hseed := hseed) after).prior) :
    q ∈ (AuthSource.dispatch (code := code) (hcode := hcode) (hseed := hseed) before).prior ∨
      q = before.position := by
  change q ∈ (after.source.moves.take after.index.val).map (fun m => after.frame.place m.1) at hq
  change q ∈ (before.source.moves.take before.index.val).map (fun m => before.frame.place m.1) ∨
    q = before.frame.place (before.source.moves[before.index.val]'before.index.isLt).1
  rcases h.graph with ⟨source, index, -⟩ | ⟨index, refine, -⟩ | ⟨-, -, first, -⟩ | ⟨branch⟩
  · refine pieces_step before.index.isLt index ?_ ?_ hq
    · rw [index, ← source]
    · unfold Dispatch.Occurrence.frame; rw [source]
  · obtain ⟨hF, htake⟩ := dispatch_pending refine
    exact pieces_step before.index.isLt index (index ▸ htake.symm) hF.symm hq
  · rw [first] at hq; exact (take_zero_map hq).elim
  · rw [fanBranch_first branch] at hq
    exact (take_zero_map hq).elim

section Tower

variable {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

end Tower

end

end Tile.Construction.Tower.BlockedOccupied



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

section Handoff

variable {n : ℕ} {ρ : Root} {bay : Fin 3} {s idx i : ℕ} {frame frame' : NativeFrame}
  {ctx' : RunContext}

end Handoff

end Tile.Construction.Passes.Out.OutgoingEnvelope



end

end

-- source: Tile.Construction.Passes.Tdn.IncomingExitCap
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdn.RouteWriters

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

open Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Tower.BlockedOccupied

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

open Tile.Construction.Passes.Cbp.MaterialStep

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}
  {finish : (Tile.Construction.Tower.History.simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

/-- The inherited marker is an actual member of every literal TDN route
body. This directly reuses the source's proved marker_ent membership. -/
theorem route_marker_mem (word : WordVersion) (pass : Fin 12) (parity : Bool)
    (turn : Fin 4) :
    Tile.Checker.TreeStock.pos (-1) 25 (-3) ∈
      ((SourcePiece.tdnRoute word pass parity).moves turn).map Prod.fst := by
  obtain ⟨entry, member, position, _⟩ := Tile.Construction.Passes.Tdn.RouteJ.marker_ent
  let mapTile := GlueLift.liftTile (d := 3) (Tile.Construction.Passes.Tdn.RouteJ.spellT pass parity)
  have hbody : Tile.Construction.Passes.Tdn.RouteJ.mvS mapTile
      (Tile.Construction.Passes.Tdn.RouteJ.sh32 0) entry ∈
      Tile.Construction.Passes.Tdn.RouteJ.routeBody mapTile word.bits.length :=
    List.mem_append_right _ (List.mem_append_right _
      (List.mem_map.mpr ⟨entry, member, rfl⟩))
  simp only [SourcePiece.moves, List.map_map, Function.comp_def]
  refine List.mem_map.mpr ⟨_, hbody, ?_⟩
  simp only [Tile.Construction.Passes.Tdn.RouteJ.mvS, position,
      Tile.Construction.Passes.Tdn.RouteJ.sh32_zero, add_zero] <;> rfl

end Tile.Construction.Passes.Tdn.RouteWriters

namespace Tile.Construction.Passes.Tdn.IncomingExitCap

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

open Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

open Tile.Construction.Passes.Cbp.MaterialStep

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}
  {finish : (Tile.Construction.Tower.History.simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

/-- The nonfinal exit guard is this actual lower-middle route entry. -/
theorem lower_exit_entry : ∃ entry ∈ Tile.Construction.Passes.Tdn.RouteJ.eLo false,
    entry.c = (31, 19, -7) := by
  have slot : ((Tile.Construction.Passes.Tdn.RouteJ.eLo false).map
      Tile.Construction.Passes.Tdn.RouteJ.EntR.c)[34]? =
      some (31, 19, -7) := by rfl
  exact List.mem_map.mp (List.mem_of_getElem? slot)

/-- The final cap is this actual lower-first route entry. -/
theorem lower_cap_entry : ∃ entry ∈ Tile.Construction.Passes.Tdn.RouteJ.eLo true,
    entry.c = (31, 18, -6) := by
  have slot : ((Tile.Construction.Passes.Tdn.RouteJ.eLo true).map
      Tile.Construction.Passes.Tdn.RouteJ.EntR.c)[32]? =
      some (31, 18, -6) := by rfl
  exact List.mem_map.mp (List.mem_of_getElem? slot)

/-- Preserve the actual local entry through the reverse segment list. -/
theorem lower_entry_route {L : Type} [DecidableEq L]
    (M : Tile.Checker.FiniteSingletonTrace.PhysicalTile 3
        Tile.Construction.Passes.Lift.Lift1RouteJ.LR →
        Tile.Checker.FiniteSingletonTrace.PhysicalTile 3 L)
    (n j : Nat) (bound : j < n) (entry : Tile.Construction.Passes.Tdn.RouteJ.EntR)
    (member : entry ∈ Tile.Construction.Passes.Tdn.RouteJ.eLo (decide (j + 1 = n))) :
    Tile.Construction.Passes.Tdn.RouteJ.mvS M (Tile.Construction.Passes.Tdn.RouteJ.sh32 (j : Int))
        entry ∈
      Tile.Construction.Passes.Tdn.RouteJ.routeBody M n := by
  apply List.mem_append_right
  apply List.mem_append_left
  apply List.mem_flatMap.mpr
  refine ⟨j, ?_, ?_⟩
  · simpa using List.mem_range.mpr bound
  · exact List.mem_map.mpr ⟨entry, List.mem_append_left _ member, rfl⟩

open Tile.Construction.Passes.Tdn.RouteWriters

end Tile.Construction.Passes.Tdn.IncomingExitCap



end

-- source: Tile.Construction.Intake.HandoffEntryGeometry
section

set_option autoImplicit false

namespace Tile.Construction.Intake.HandoffEntryGeometry

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Checker.TreeStock (pos)

open Tile.Construction.Prefix.Source Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

theorem entry_of_lift_context (after : Occurrence) (word : WordVersion)
    (parity : Tile.Construction.Passes.Delay.Control.Parity)
    (hcontext : after.source.context = ⟨word,.lift1 parity⟩)
    (hfirst : after.index.val = 0) :
    IsEntry (code := code) (hcode := hcode) (hseed := hseed) (.outgoing after) := by
  rcases after with ⟨ref,parent,src,frame,hframe,hne,index,choice,hchoice⟩
  cases src <;> simp_all [SourcePiece.context,IsEntry]

theorem entry_of_copy_context (after : Occurrence) (word : WordVersion)
    (parity : Tile.Construction.Passes.Delay.Control.Parity) (pass : Fin 2) (mode : Bool)
    (hcontext : after.source.context = ⟨word,.copy parity pass mode⟩)
    (hfirst : after.index.val = 0) :
    IsEntry (code := code) (hcode := hcode) (hseed := hseed) (.outgoing after) := by
  rcases after with ⟨ref,parent,src,frame,hframe,hne,index,choice,hchoice⟩
  cases src <;> simp_all [SourcePiece.context,IsEntry]

theorem bterm_handoff_entry (before after : Occurrence)
    {word : WordVersion} {side : Fin 4} {odd : Bool} {exit : OutExit word side odd}
    (hsource : before.source = .bterm word side odd exit)
    (htarget : before.source.handoff before.frame =
      some (.outgoing after.source.context after.frame))
    (hfirst : after.index.val = 0) :
    IsEntry (code := code) (hcode := hcode) (hseed := hseed) (.outgoing after) := by
  rw [hsource] at htarget
  simp only [SourcePiece.handoff,Option.some.injEq,HandoffTarget.outgoing.injEq] at htarget
  exact entry_of_lift_context after _ _ htarget.1.symm hfirst

theorem lift_handoff_entry (before after : Occurrence)
    {word : WordVersion} {parity : Tile.Construction.Passes.Delay.Control.Parity}
    {key : Tile.Construction.Passes.Lift.Lft1Route.RouteKey}
    {live : Tile.Construction.Passes.Lift.Lft1Shear.finalRouteKey
        (Engine.finalState .lift1 word.bits) = some key}
    (hsource : before.source = .lift1 word parity key live)
    (htarget : before.source.handoff before.frame =
      some (.outgoing after.source.context after.frame))
    (hfirst : after.index.val = 0) :
    IsEntry (code := code) (hcode := hcode) (hseed := hseed) (.outgoing after) := by
  rw [hsource] at htarget
  simp only [SourcePiece.handoff,Option.some.injEq,HandoffTarget.outgoing.injEq] at htarget
  exact entry_of_copy_context after _ _ _ _ htarget.1.symm hfirst

theorem copy_zero_handoff_entry (before after : Occurrence)
    {word : WordVersion} {parity : Tile.Construction.Passes.Delay.Control.Parity} {pass : Fin 2}
        {mode : Bool}
    (hsource : before.source = .copy word parity pass mode) (hpass : pass.val = 0)
    (htarget : before.source.handoff before.frame =
      some (.outgoing after.source.context after.frame))
    (hfirst : after.index.val = 0) :
    IsEntry (code := code) (hcode := hcode) (hseed := hseed) (.outgoing after) := by
  rw [hsource] at htarget
  simp only [SourcePiece.handoff,hpass,if_true,Option.some.injEq,
    HandoffTarget.outgoing.injEq] at htarget
  exact entry_of_copy_context after _ _ _ _ htarget.1.symm hfirst

theorem column_zero_of_producer {L c : Nat} (hc : c < L)
    (h : Position.translate (columnOrigin L c) (pos (-1) 1 0) = pos (-1) 1 0) : c = 0 := by
  rw [Tile.Construction.Passes.Fup.Links.columnOrigin_eq hc] at h
  have hx := congrFun h 0
  simp [Position.translate_apply,Tile.Checker.TreeStock.pos] at hx
  omega

theorem terminal_producer_ne {L : Nat} {x y z : Int} (hL : 0 < L)
    (h : Position.translate (columnOrigin L (L-1)) (pos x y z) = pos (-1) 1 0)
    (hx : 0 ≤ x) : False := by
  rw [Tile.Construction.Passes.Fup.Links.columnOrigin_eq (by omega)] at h
  have he := congrFun h 0
  simp [Position.translate_apply,Tile.Checker.TreeStock.pos] at he
  omega

/-- At the first move, the literal source producer determines an actual run entry. -/
theorem entry_of_producer (after : Occurrence) (hfirst : after.index.val = 0)
    (hproducer : after.source.producer = pos (-1) 1 0) :
    IsEntry (code := code) (hcode := hcode) (hseed := hseed) (.outgoing after) := by
  rcases after with ⟨ref,parent,src,frame,hframe,hne,index,choice,hchoice⟩
  cases src <;> simp only [SourcePiece.producer] at hproducer <;>
    simp only [SourcePiece.context] at hne <;> simp only [IsEntry]
  all_goals try simp only [cbpStationOrigin_eq] at hproducer
  all_goals first
    | exact hfirst
    | (refine ⟨?_,hfirst⟩; apply column_zero_of_producer _ hproducer; omega)
    | exact (terminal_producer_ne (List.length_pos_iff.mpr hne) hproducer (by omega)).elim

theorem frame_place_inj (frame : NativeFrame) {u v : Position 3}
    (h : frame.place u = frame.place v) : u = v := by
  apply QuarterTurn.rotatePosition_injective (Tile.Construction.Native.QT.rhoPow frame.turn.val)
  exact add_left_cancel h

/-- A handoff gate at the shifted entry producer enters the next run. -/
theorem entry_of_handoff_gate (before after : Occurrence)
    (hsuccessor : SourceSuccessor before after) (hfirst : after.index.val = 0)
    (shift : Position 3) (hframe : after.frame = before.frame.shift shift)
    (hgate : before.localMove.1 = shift + pos (-1) 1 0) :
    IsEntry (code := code) (hcode := hcode) (hseed := hseed) (.outgoing after) := by
  apply entry_of_producer after hfirst
  have hpos := hsuccessor.position
  change before.frame.place before.localMove.1 = after.frame.place after.predecessorLocal at hpos
  simp only [Occurrence.predecessorLocal,dif_pos hfirst] at hpos
  rw [hframe,Tile.Construction.Tower.PredSeams.frame_shift_place,hgate] at hpos
  exact (add_left_cancel (frame_place_inj _ hpos)).symm

/-- All outgoing TDN route handoffs enter column zero of the next run. -/
theorem tdn_handoff_entry (before after : Occurrence)
    {word : WordVersion} {pass : Fin 12} {parity : Bool}
    (hsource : before.source = .tdnRoute word pass parity)
    (hsuccessor : SourceSuccessor before after)
    (htarget : before.source.handoff before.frame =
      some (.outgoing after.source.context after.frame))
    (hlast : before.index.val+1 = (before.source.moves before.frame.turn).length)
    (hfirst : after.index.val = 0) :
    IsEntry (code := code) (hcode := hcode) (hseed := hseed) (.outgoing after) := by
  have hframe : after.frame = before.frame.shift (pos 0 17 (-7)) := by
    rw [hsource] at htarget
    simp only [SourcePiece.handoff] at htarget
    split at htarget
    · simp only [Option.some.injEq,HandoffTarget.outgoing.injEq] at htarget
      exact htarget.2.symm
    · simp at htarget
  apply entry_of_handoff_gate before after hsuccessor hfirst (pos 0 17 (-7)) hframe
  obtain ⟨t,ht⟩ := Tile.Construction.Tower.PredSeams.tdnRoute_last word pass parity
      before.frame.turn
  have ht' : (before.source.moves before.frame.turn).getLast? =
      some (pos (-1) 18 (-7),t) := by rw [hsource]; exact ht
  unfold Occurrence.localMove
  rw [Tile.Construction.Tower.PredSeams.getElem_of_getLast? _ _ before.index.isLt hlast ht']
  funext i
  fin_cases i <;> norm_num [pos]

/-- The last TDM route move is the same gate used by the TDN route body. -/
theorem tdmRoute_last (word : WordVersion) (pass : Fin 3) (mode parity : Bool) (j : Fin 4) :
    ∃ t, ((SourcePiece.tdmRoute word pass mode parity).moves j).getLast? =
      some (pos (-1) 18 (-7),t) := by
  obtain ⟨en,hen,hc,-⟩ := Tile.Construction.Passes.Tdn.RouteJ.gate_ent
  refine ⟨plainTile j ((GlueLift.liftTile (tdmRouteSpell pass mode parity)) en.t),?_⟩
  simp only [SourcePiece.moves,Tile.Construction.Passes.Tdn.RouteJ.routeBody,List.getLast?_map]
  rw [Tile.Construction.Tower.PredSeams.getLast?_append_of _ _
    (Tile.Construction.Tower.PredSeams.getLast?_append_of _ _ (by rw [List.getLast?_map,hen]; rfl))]
  simp only [Option.map_some,Tile.Construction.Passes.Tdn.RouteJ.mvS,hc,
      Tile.Construction.Passes.Tdn.RouteJ.sh32_zero,add_zero]
  rfl

/-- Both continuing and final TDM route handoffs enter the next run. -/
theorem tdm_handoff_entry (before after : Occurrence)
    {word : WordVersion} {pass : Fin 3} {mode parity : Bool}
    (hsource : before.source = .tdmRoute word pass mode parity)
    (hsuccessor : SourceSuccessor before after)
    (htarget : before.source.handoff before.frame =
      some (.outgoing after.source.context after.frame))
    (hlast : before.index.val+1 = (before.source.moves before.frame.turn).length)
    (hfirst : after.index.val = 0) :
    IsEntry (code := code) (hcode := hcode) (hseed := hseed) (.outgoing after) := by
  have hframe : after.frame = before.frame.shift (pos 0 17 (-7)) := by
    rw [hsource] at htarget
    simp only [SourcePiece.handoff] at htarget
    split at htarget <;>
      simp only [Option.some.injEq,HandoffTarget.outgoing.injEq] at htarget <;>
      exact htarget.2.symm
  apply entry_of_handoff_gate before after hsuccessor hfirst (pos 0 17 (-7)) hframe
  obtain ⟨t,ht⟩ := tdmRoute_last word pass mode parity before.frame.turn
  have ht' : (before.source.moves before.frame.turn).getLast? =
      some (pos (-1) 18 (-7),t) := by rw [hsource]; exact ht
  unfold Occurrence.localMove
  rw [Tile.Construction.Tower.PredSeams.getElem_of_getLast? _ _ before.index.isLt hlast ht']
  funext i
  fin_cases i <;> norm_num [pos]

theorem last_of_position {β : Type} {xs : List (Position 3 × β)} {p : Position 3}
    (h : (xs.map Prod.fst).getLast? = some p) : ∃ t, xs.getLast? = some (p,t) := by
  rw [List.getLast?_map] at h
  cases hx : xs.getLast? with
  | none => simp only [hx,Option.map_none,reduceCtorEq] at h
  | some m =>
      simp only [hx,Option.map_some,Option.some.injEq] at h
      exact ⟨m.2,congrArg some (Prod.ext h rfl)⟩

/-- The TRAVEL keyed return ends at its gate for every word length. -/
theorem travelRoute_last (word : WordVersion) (parity :
    Tile.Construction.Passes.Delay.Control.Parity)
    (mode : Tile.Construction.Travel.TrvKey.Mode) (key : Tile.Construction.Travel.TrvKey.Key)
    (live : Tile.Construction.Travel.TrvControl.finalKey
        (Engine.finalState (.travel mode) word.bits) = some (.live key))
    (j : Fin 4) :
    ∃ t, ((SourcePiece.travelRoute word parity mode key live).moves j).getLast? =
      some (pos (-1) 18 0,t) := by
  apply last_of_position
  have hhead : ((Tile.Construction.Passes.Out.BtermLiftJ.headPiece.map
      (Tile.Construction.Passes.Out.BtermLiftJ.toMove (Tile.Construction.Passes.Out.BtermLiftJ.sh
      0))).map
      Prod.fst).getLast? = some (pos (-1) 18 0) := by decide +kernel
  have hbody : ((Tile.Construction.Passes.Out.BtermLiftJ.bodyM (word.bits.length-1)).map
      Prod.fst).getLast? =
      some (pos (-1) 18 0) := by
    simp only [Tile.Construction.Passes.Out.BtermLiftJ.bodyM,List.map_append,List.getLast?_append,
        hhead,Option.some_or]
  simp only [SourcePiece.moves,Tile.Construction.Travel.J.trvRoute,
      Tile.Construction.Travel.J.outRouteRL,
    List.map_map,Function.comp_def,Tile.Construction.Passes.Lift.Lift1J.relabelMove,List.map_cons]
  exact Tile.Construction.Tower.PredSeams.getLast?_append_of [_] _ hbody

/-- Every TRAVEL keyed-route handoff enters the target run. -/
theorem travel_handoff_entry (before after : Occurrence)
    {word : WordVersion} {parity : Tile.Construction.Passes.Delay.Control.Parity}
        {mode : Tile.Construction.Travel.TrvKey.Mode}
    {key : Tile.Construction.Travel.TrvKey.Key}
    {live : Tile.Construction.Travel.TrvControl.finalKey
        (Engine.finalState (.travel mode) word.bits) = some (.live key)}
    (hsource : before.source = .travelRoute word parity mode key live)
    (hsuccessor : SourceSuccessor before after)
    (htarget : before.source.handoff before.frame =
      some (.outgoing after.source.context after.frame))
    (hlast : before.index.val+1 = (before.source.moves before.frame.turn).length)
    (hfirst : after.index.val = 0) :
    IsEntry (code := code) (hcode := hcode) (hseed := hseed) (.outgoing after) := by
  have hframe : after.frame = before.frame.shift (pos 0 17 0) := by
    rw [hsource] at htarget
    simp only [SourcePiece.handoff,travelReceiver] at htarget
    split at htarget <;>
      simp only [Option.some.injEq,HandoffTarget.outgoing.injEq] at htarget <;>
      exact htarget.2.symm
  apply entry_of_handoff_gate before after hsuccessor hfirst (pos 0 17 0) hframe
  obtain ⟨t,ht⟩ := travelRoute_last word parity mode key live before.frame.turn
  have ht' : (before.source.moves before.frame.turn).getLast? =
      some (pos (-1) 18 0,t) := by rw [hsource]; exact ht
  unfold Occurrence.localMove
  rw [Tile.Construction.Tower.PredSeams.getElem_of_getLast? _ _ before.index.isLt hlast ht']
  funext i
  fin_cases i <;> norm_num [pos]

theorem getLast?_cons_of {α : Type} (a : α) (xs : List α) {m : α}
    (h : xs.getLast? = some m) : (a :: xs).getLast? = some m :=
  Tile.Construction.Tower.PredSeams.getLast?_append_of [a] xs h

theorem shearGo_last_position (xs : List Tile.Construction.Passes.Lift.Lft1Shear.Move) :
    ∀ (a b m : Tile.Construction.Passes.Lift.Lft1Shear.Move), b.1 =
        (Tile.Construction.Passes.Lift.Lft1Shear.shifted a).1 →
      (a :: xs).getLast? = some m →
      ∃ t, (Tile.Construction.Passes.Lift.Lft1Shear.shearGo a b xs).getLast? =
        some ((Tile.Construction.Passes.Lift.Lft1Shear.shifted m).1,t) := by
  induction xs with
  | nil =>
      intro a b m hb hm
      simp only [List.getLast?_singleton,Option.some.injEq] at hm
      subst m
      exact ⟨b.2,congrArg some (Prod.ext hb rfl)⟩
  | cons c xs ih =>
      intro a b m hb hm
      have hm' : (c :: xs).getLast? = some m := by
        simpa only [List.getLast?_cons_cons] using hm
      simp only [Tile.Construction.Passes.Lift.Lft1Shear.shearGo]
      split
      · obtain ⟨t,ht⟩ := ih c (Tile.Construction.Passes.Lift.Lft1Shear.afterBridge
          (Tile.Construction.Passes.Lift.Lft1Shear.shifted c)
              (Tile.Construction.Passes.Lift.Lft1Shear.crossedGlue a true) true) m rfl hm'
        exact ⟨t,getLast?_cons_of _ _ (Tile.Construction.Tower.PredSeams.getLast?_append_of _ _ ht)⟩
      · split
        · obtain ⟨t,ht⟩ := ih c (Tile.Construction.Passes.Lift.Lft1Shear.afterBridge
            (Tile.Construction.Passes.Lift.Lft1Shear.shifted c)
                (Tile.Construction.Passes.Lift.Lft1Shear.crossedGlue a false) false) m rfl hm'
          exact ⟨t,getLast?_cons_of _ _ (Tile.Construction.Tower.PredSeams.getLast?_append_of _ _
              ht)⟩
        · obtain ⟨t,ht⟩ := ih c (Tile.Construction.Passes.Lift.Lft1Shear.shifted c) m rfl hm'
          exact ⟨t,getLast?_cons_of _ _ ht⟩

theorem shearMoves_last_position {xs : List Tile.Construction.Passes.Lift.Lft1Shear.Move}
    {m : Tile.Construction.Passes.Lift.Lft1Shear.Move} (h : xs.getLast? = some m) :
    ∃ t, (Tile.Construction.Passes.Lift.Lft1Shear.shearMoves xs).getLast? =
      some ((Tile.Construction.Passes.Lift.Lft1Shear.shifted m).1,t) := by
  cases xs with
  | nil => simp at h
  | cons a xs => exact shearGo_last_position xs a (Tile.Construction.Passes.Lift.Lft1Shear.shifted
                  a) m rfl h

theorem setLastLaunch_positions (xs : List Tile.Construction.Passes.Lift.Lft1Shear.Move)
    (launch : String) :
    (Tile.Construction.Passes.Lift.CopyFamily.setLastLaunch xs launch).map Prod.fst =
        xs.map Prod.fst := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
      cases xs with
      | nil => rfl
      | cons b xs => exact congrArg (List.cons a.1) ih

/-- COPY's source-order shear preserves its final gate and adds the upper-level offset. -/
theorem copy_last (word : WordVersion) (parity : Tile.Construction.Passes.Delay.Control.Parity)
    (pass : Fin 2) (mode : Bool) (j : Fin 4) :
    ∃ t, ((SourcePiece.copy word parity pass mode).moves j).getLast? =
      some (pos (-1) 18 7,t) := by
  have hhead : ((Tile.Construction.Passes.Lift.Lft1Route.headPiece parity .D).map
      Prod.fst).getLast? =
      some (pos (-1) 18 0) := by
    cases parity <;> decide +kernel
  have hroute : ((Tile.Construction.Passes.Lift.Lft1Route.routePieceN parity .D
      word.bits.length).map Prod.fst).getLast? =
      some (pos (-1) 18 0) := by
    simp only [Tile.Construction.Passes.Lift.Lft1Route.routePieceN,List.map_append,
        List.getLast?_append,hhead,Option.some_or]
  have hordered : ((Tile.Construction.Passes.Lift.CopyFamily.orderedPass parity pass mode
      word.bits).map Prod.fst).getLast? =
      some (pos (-1) 18 0) := by
    simp only [Tile.Construction.Passes.Lift.CopyFamily.orderedPass,List.map_append,
        setLastLaunch_positions,List.getLast?_append,
      List.map_map,Function.comp_def]
    rw [hroute]
    rfl
  obtain ⟨t,ht⟩ := last_of_position hordered
  obtain ⟨u,hu⟩ := shearMoves_last_position ht
  refine ⟨plainTile j u,?_⟩
  simp only [SourcePiece.moves,Tile.Construction.Passes.Lift.CopyFamily.shearedPass,
      List.getLast?_map,hu,Option.map_some]
  congr 1

/-- The second COPY pass enters TRAVEL in the shifted upper frame. -/
theorem copy_one_handoff_entry (before after : Occurrence)
    {word : WordVersion} {parity : Tile.Construction.Passes.Delay.Control.Parity} {pass : Fin 2}
        {mode : Bool}
    (hsource : before.source = .copy word parity pass mode) (hpass : pass.val ≠ 0)
    (hsuccessor : SourceSuccessor before after)
    (htarget : before.source.handoff before.frame =
      some (.outgoing after.source.context after.frame))
    (hlast : before.index.val+1 = (before.source.moves before.frame.turn).length)
    (hfirst : after.index.val = 0) :
    IsEntry (code := code) (hcode := hcode) (hseed := hseed) (.outgoing after) := by
  have hframe : after.frame = before.frame.shift (pos 0 17 7) := by
    rw [hsource] at htarget
    simp only [SourcePiece.handoff,if_neg hpass,Option.some.injEq,HandoffTarget.outgoing.injEq]
        at htarget
    exact htarget.2.symm
  apply entry_of_handoff_gate before after hsuccessor hfirst (pos 0 17 7) hframe
  obtain ⟨t,ht⟩ := copy_last word parity pass mode before.frame.turn
  have ht' : (before.source.moves before.frame.turn).getLast? =
      some (pos (-1) 18 7,t) := by rw [hsource]; exact ht
  unfold Occurrence.localMove
  rw [Tile.Construction.Tower.PredSeams.getElem_of_getLast? _ _ before.index.isLt hlast ht']
  funext i
  fin_cases i <;> norm_num [pos]

theorem drop_last_of_ne_nil {α : Type} (xs : List α) (k : Nat) (hne : xs.drop k ≠ []) :
    (xs.drop k).getLast? = xs.getLast? := by
  induction k generalizing xs with
  | zero => rfl
  | succ k ih =>
      cases xs with
      | nil => simp at hne
      | cons a xs =>
          change xs.drop k ≠ [] at hne
          change (xs.drop k).getLast? = (a :: xs).getLast?
          have he := ih xs hne
          cases xs with
          | nil => simp at hne
          | cons b xs => simpa only [List.getLast?_cons_cons] using he

theorem shift_shift (frame : NativeFrame) (a b : Position 3) :
    (frame.shift a).shift b = frame.shift (a+b) :=
  congrArg (fun origin => (⟨origin,frame.turn⟩ : NativeFrame))
    (Tile.Construction.Tower.PredSeams.frame_shift_place frame a b)

/-- Consecutive DELAY generations use the literal upward frame shift. -/
theorem delay_next_frame (run : DelayRun) :
    run.next.frame = run.frame.shift (pos 0 17 0) := by
  change run.entryFrame.shift (pos 0 (17 * ((run.generation+1 : Nat) : Int)) 0) =
    (run.entryFrame.shift (pos 0 (17 * (run.generation : Int)) 0)).shift (pos 0 17 0)
  rw [shift_shift]
  congr 1
  funext i
  fin_cases i <;> simp [pos] <;> ring

theorem delay_continuing_last (mode : Tile.Construction.Passes.Delay.Control.Mode)
    (parity : Tile.Construction.Passes.Delay.Control.Parity)
        (key : Tile.Construction.Passes.Delay.Control.DKey) (L : Nat) :
    ∃ t, (Tile.Construction.Passes.Delay.StructuralRouteContinuation.continuingPiece mode parity key
        0 0 L).getLast? =
      some (pos (-1) 18 0,t) := by
  apply last_of_position
  have hhead : ((Tile.Construction.Passes.Delay.StructuralRouteContinuation.headPiece mode parity
      key
      (Tile.Construction.Passes.Delay.StructuralRouteContinuation.nextLaunch mode parity key) (-1)
          0).map Prod.fst).getLast? =
      some (pos (-1) 18 0) := by
    simp only [Tile.Construction.Passes.Delay.StructuralRouteContinuation.headPiece,List.map_map,
        Function.comp_def]
    decide +kernel
  simp only [Tile.Construction.Passes.Delay.StructuralRouteContinuation.continuingPiece,
      List.map_append,List.getLast?_append,
    hhead,Option.some_or,zero_sub]

theorem entry_of_delay_gate (before after : Occurrence) (run : DelayRun)
    (hsuccessor : SourceSuccessor before after) (hfirst : after.index.val = 0)
    (hbefore : before.frame = run.frame) (hafter : after.frame = run.next.frame)
    (hgate : before.localMove.1 = pos (-1) 18 0) :
    IsEntry (code := code) (hcode := hcode) (hseed := hseed) (.outgoing after) := by
  apply entry_of_handoff_gate before after hsuccessor hfirst (pos 0 17 0)
  · rw [hbefore,hafter,delay_next_frame]
  · rw [hgate]
    funext i
    fin_cases i <;> norm_num [pos]

/-- An idle DELAY reset enters the next generation at column zero. -/
theorem delay_idle_handoff_entry (before after : Occurrence) {run : DelayRun} {phase : Nat}
    {key : run.key = .idle phase}
    (hsource : before.source = .delayIdle run phase key)
    (hsuccessor : SourceSuccessor before after)
    (htarget : before.source.handoff before.frame =
      some (.outgoing after.source.context after.frame))
    (hlast : before.index.val+1 = (before.source.moves before.frame.turn).length)
    (hfirst : after.index.val = 0) :
    IsEntry (code := code) (hcode := hcode) (hseed := hseed) (.outgoing after) := by
  have hbefore : before.frame = run.frame := by
    have h := before.frame_eq
    simpa only [hsource,SourcePiece.FrameCompatible,SourcePiece.context] using h
  have hafter : after.frame = run.next.frame := by
    rw [hsource] at htarget
    simp only [SourcePiece.handoff,Option.some.injEq,HandoffTarget.outgoing.injEq] at htarget
    exact htarget.2.symm
  apply entry_of_delay_gate before after run hsuccessor hfirst hbefore hafter
  obtain ⟨t,ht⟩ := delay_continuing_last run.mode run.parity (.idle phase) run.word.bits.length
  have ht' : (before.source.moves before.frame.turn).getLast? =
      some (pos (-1) 18 0,delayTile before.frame.turn t) := by
    rw [hsource]
    simp only [SourcePiece.moves,List.getLast?_map,ht,Option.map_some]
  unfold Occurrence.localMove
  rw [Tile.Construction.Tower.PredSeams.getElem_of_getLast? _ _ before.index.isLt hlast ht']

/-- A continuing DELAY deposit tail also enters the next generation at column zero. -/
theorem delay_tail_handoff_entry (before after : Occurrence) {run : DelayRun}
    {deposit : ∃ phase bit first final, run.key = .deposit phase bit first final}
    {continuing : Tile.Construction.Passes.Delay.West.continuing run.key = true}
    (hsource : before.source = .delayTail run deposit continuing)
    (hsuccessor : SourceSuccessor before after)
    (htarget : before.source.handoff before.frame =
      some (.outgoing after.source.context after.frame))
    (hlast : before.index.val+1 = (before.source.moves before.frame.turn).length)
    (hfirst : after.index.val = 0) :
    IsEntry (code := code) (hcode := hcode) (hseed := hseed) (.outgoing after) := by
  have hbefore : before.frame = run.frame := by
    have h := before.frame_eq
    simpa only [hsource,SourcePiece.FrameCompatible,SourcePiece.context] using h
  have hafter : after.frame = run.next.frame := by
    rw [hsource] at htarget
    simp only [SourcePiece.handoff,Option.some.injEq,HandoffTarget.outgoing.injEq] at htarget
    exact htarget.2.symm
  apply entry_of_delay_gate before after run hsuccessor hfirst hbefore hafter
  let xs := Tile.Construction.Passes.Delay.StructuralRouteContinuation.continuingPiece run.mode
      run.parity run.key
    0 0 run.word.bits.length
  let cut := (Tile.Construction.Passes.Delay.StructuralRouteGeometry.prefixPoints
      (32*(run.word.bits.length : Int)-1) 0 run.key).length
  have hne : xs.drop cut ≠ [] := by
    intro hnil
    have hlen := before.index.isLt
    have hz : before.source.moves before.frame.turn = [] := by
      rw [hsource]
      change (xs.drop cut).map (fun m => (m.1,delayTile before.frame.turn m.2)) = []
      rw [hnil]
      rfl
    have hzlen := congrArg List.length hz
    simp only [List.length_nil] at hzlen
    omega
  obtain ⟨t,ht⟩ := delay_continuing_last run.mode run.parity run.key run.word.bits.length
  have hdrop : (xs.drop cut).getLast? = some (pos (-1) 18 0,t) :=
    (drop_last_of_ne_nil xs cut hne).trans ht
  have ht' : (before.source.moves before.frame.turn).getLast? =
      some (pos (-1) 18 0,delayTile before.frame.turn t) := by
    rw [hsource]
    change ((xs.drop cut).map (fun m => (m.1,delayTile before.frame.turn m.2))).getLast? = _
    rw [List.getLast?_map,hdrop]
    rfl
  unfold Occurrence.localMove
  rw [Tile.Construction.Tower.PredSeams.getElem_of_getLast? _ _ before.index.isLt hlast ht']

end

end Tile.Construction.Intake.HandoffEntryGeometry



end

-- source: Tile.Construction.Passes.Out.OutgoingParentCover
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Out.OutgoingParentCover

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Checker.TreeStock (pos)

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

open Tile.Construction.Passes.Cbp.MaterialStep

open Tile.Construction.Passes.Out.OutgoingSource

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}

/-- Every outgoing entry, including LIFT1 and COPY, has source index zero. -/
theorem outgoing_entry_index (after : Occurrence)
    (entry : IsEntry (AuthSource.outgoing (code := code) (hcode := hcode)
      (hseed := hseed) after)) : after.index.val = 0 := by
  rcases after with ⟨ref, parent, source, frame, frame_eq, word, index, choice, choice_eq⟩
  change index.val = 0
  cases source <;> simp only [IsEntry] at entry <;> omega

/-- An ordinary piece join cannot enter a whole outgoing stage. Its
station targets increase the column; its other targets are not entries. -/
theorem outgoing_join_not_entry (after : Occurrence) (source : SourcePiece)
    (entry : IsEntry (AuthSource.outgoing (code := code) (hcode := hcode)
      (hseed := hseed) after)) (join : PieceJoin source after.source) : False := by
  cases hs : after.source <;> simp only [IsEntry, hs] at entry <;>
    rw [hs] at join <;> cases join <;> omega

/-- The source graph into an outgoing entry retains the actual previous
handoff target and last index; serial/pending/local joins are impossible. -/
theorem outgoing_entry_handoff {before after : Occurrence}
    (entry : IsEntry (AuthSource.outgoing (code := code) (hcode := hcode)
      (hseed := hseed) after)) (edge : SourceSuccessor before after) :
    before.source.handoff before.frame =
        some (.outgoing after.source.context after.frame) ∧
      before.index.val + 1 = (before.source.moves before.frame.turn).length := by
  have first := outgoing_entry_index after entry
  rcases edge.graph with ⟨source, frame, index, choice⟩ |
      ⟨frame, index, refinement, choice⟩ | ⟨join, frame, last, first', choice⟩ |
      ⟨target, last, first', choice⟩
  · omega
  · omega
  · exact (outgoing_join_not_entry after before.source entry join).elim
  · exact ⟨target, last⟩

/-- All outgoing entry producers reduce to the same exact strip parent
coordinate. This uses only the existing source-origin definitions. -/
theorem outgoing_entry_parent_position (after : Occurrence)
    (entry : IsEntry (AuthSource.outgoing (code := code) (hcode := hcode)
      (hseed := hseed) after)) :
    after.predecessorPosition = after.frame.place (pos (-1) 1 0) := by
  have first := outgoing_entry_index after entry
  unfold Occurrence.predecessorPosition Occurrence.predecessorLocal
  rw [dif_pos first]
  congr 1
  cases hs : after.source <;> simp only [IsEntry, hs] at entry <;>
    simp only [hs, SourcePiece.producer]
  all_goals
    obtain ⟨firstColumn, _⟩ := entry
    rw [firstColumn]
    funext axis
    simp [columnOrigin, stationOrigin, cbpStationOrigin, Position.translate]

variable {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

/-- The literal parent need at an actual outgoing entry has the actual
earlier raw parent as both writer and auxiliary. The recipe retains all
source context/frame/handoff data of that same actual parent. -/
theorem outgoing_parent_cover {raw : RawSkeleton history}
    {c : history.NonseedOccurrence} (prev : Prior history c)
    (reg : AuthRegistration history c) (edgeData : EdgeData (raw := raw) prev reg)
    (after : Occurrence) (registered : reg.source = .outgoing after)
    (entry : IsEntry reg.source) :
    Nonempty (SourceCover prev (.outgoing after.source.context after.frame)
      ⟨.parent, after.frame.place (pos (-1) 1 0)⟩) := by
  have entry' : IsEntry (AuthSource.outgoing (code := code) (hcode := hcode)
      (hseed := hseed) after) := registered ▸ entry
  have entrySite := outgoing_entry_parent_position after entry'
  cases href : (raw.parent c).atom.ref with
  | seed a =>
    have hi := edgeData.2.1 a href
    rw [registered] at hi
    exact (hi : False).elim
  | birth m =>
    obtain ⟨parent, hp, _, edge⟩ := edgeData.2.2 m href
    rw [registered] at edge
    generalize hps : (prev parent hp).source = ps at edge
    cases edge with
    | outgoing before _ successor =>
      obtain ⟨target, last⟩ := outgoing_entry_handoff entry' successor
      let recipe : Recipe code hcode hseed (.outgoing after.source.context after.frame)
          ⟨.parent, after.frame.place (pos (-1) 1 0)⟩ :=
        .outgoing after.source.context after.frame _ before before target last rfl rfl
          (successor.position.trans entrySite)
      refine ⟨{ recipe := recipe, writer := ?_, auxiliary := ?_ }⟩
      · intro s hs
        change some (AuthSource.outgoing before) = some s at hs
        cases hs
        exact ⟨parent, hp, hps⟩
      · intro s hs
        change s ∈ [AuthSource.outgoing before] at hs
        simp only [List.mem_singleton] at hs
        subst s
        exact ⟨parent, hp, hps⟩
    | dispatchOutgoing before _ successor =>
      have join := successor.graph
      unfold Dispatch.OutgoingJoin at join
      split at join
      next root live bay word side odd column trace parentSource childSource =>
        obtain ⟨wordEq, sideEq, oddEq, _, _, frameEq, _, _⟩ := join
        have contextWord : after.source.context.word = root.bayWord bay before.parent := by
          rw [childSource]
          exact wordEq
        have contextKind : after.source.context.kind = .out root.side (!root.fanParity) := by
          rw [childSource]
          change RunKind.out side odd = _
          rw [sideEq, oddEq]
        have allowed : FanWriter root before.source := by
          simp only [parentSource, FanWriter]
        let recipe : Recipe code hcode hseed (.outgoing after.source.context after.frame)
            ⟨.parent, after.frame.place (pos (-1) 1 0)⟩ :=
          .fanOutgoing after.source.context after.frame _ before before root live bay
            parentSource contextWord contextKind frameEq allowed
            (successor.position.trans entrySite)
        refine ⟨{ recipe := recipe, writer := ?_, auxiliary := ?_ }⟩
        · intro s hs
          change some (AuthSource.dispatch before) = some s at hs
          cases hs
          exact ⟨parent, hp, hps⟩
        · intro s hs
          change s ∈ [AuthSource.dispatch before] at hs
          simp only [List.mem_singleton] at hs
          subst s
          exact ⟨parent, hp, hps⟩
      · exact join.elim

/-- The parent-tagged obligation in the existing strip is literal; this
small list inversion uses the accepted cp01/cp04 simp-list normalization. -/
theorem strip_parent_eq (word : WordVersion) (frame : NativeFrame)
    {need : Need} (member : need ∈ strip word frame) (kind : need.kind = .parent) :
    need = ⟨.parent, frame.place (pos (-1) 1 0)⟩ := by
  unfold strip at member
  rcases List.mem_append.mp member with member | member
  · obtain ⟨column, _, atColumn⟩ := List.mem_flatMap.mp member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at atColumn
    rcases atColumn with rfl | rfl <;> cases kind
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl
    · cases kind
    · cases kind
    · rfl

/-- Exact-index parent branch for every actual outgoing entry. -/
theorem outgoing_parent_branch {raw : RawSkeleton history}
    {c : history.NonseedOccurrence} (prev : Prior history c)
    (reg : AuthRegistration history c) (edgeData : EdgeData (raw := raw) prev reg)
    (after : Occurrence) (registered : reg.source = .outgoing after)
    (entry : IsEntry reg.source)
    (i : Fin (needs hcode hseed (.outgoing after.source.context after.frame)).length)
    (kind : ((needs hcode hseed (.outgoing after.source.context after.frame)).get i).kind =
      .parent) :
    Nonempty (SourceCover prev (.outgoing after.source.context after.frame)
      ((needs hcode hseed (.outgoing after.source.context after.frame)).get i)) := by
  have member : (needs hcode hseed (.outgoing after.source.context after.frame)).get i ∈
      needs hcode hseed (.outgoing after.source.context after.frame) :=
    List.mem_iff_get.mpr ⟨i, rfl⟩
  have inStrip : (needs hcode hseed (.outgoing after.source.context after.frame)).get i ∈
      strip after.source.context.word after.frame := by
    simpa only [needs] using member
  rw [strip_parent_eq _ _ inStrip kind]
  exact outgoing_parent_cover prev reg edgeData after registered entry

end Tile.Construction.Passes.Out.OutgoingParentCover



end

-- source: Tile.Construction.Passes.Cbp.NonzeroCbpReadCover
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Cbp.NonzeroCbpReadGeometry

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Checker.TreeStock (pos)

open Tile.Construction.Passes.Out.OutgoingSource

noncomputable section

/-- One coordinate projection in the existing even source shape. -/
theorem even_store_get (side : Fin 4) (read written : Bool) :
    (((Tile.Construction.Family.Select.evenData side).slots read written)[34 -
      (if read then 4 else 0) - (if written then 2 else 0)]?).map Prod.fst =
      some (pos 2 (if written then 17 else 19) 0) := by
  fin_cases side <;> cases read <;> cases written <;> rfl

/-- One coordinate projection in the installed odd source shape, after the
actual Tile.Construction.Passes.Cbp.Elbow.elbowSlots transformation. The desired site is retained
after the earlier elbow triple; its ordinal is two later than the even site's. -/
theorem odd_store_get (side : Fin 4) (read written : Bool) :
    (((Tile.Construction.Family.Select.oddData side).elbow.slots read written)[36 -
      (if read then 4 else 0) - (if written then 2 else 0)]?).map Prod.fst =
      some (pos 2 (if written then 17 else 19) 0) := by
  fin_cases side <;> cases read <;> cases written <;> rfl

/-- Both branches use cbpData itself, rather than a prospective replacement
shape. No parity rewriting occurs beneath a dependent CbpColumn. -/
theorem cbp_store_get (side : Fin 4) (odd read written : Bool) :
    (((cbpData side odd).slots read written)[(if odd then 36 else 34) -
      (if read then 4 else 0) - (if written then 2 else 0)]?).map Prod.fst =
      some (pos 2 (if written then 17 else 19) 0) := by
  cases odd with
  | false => exact even_store_get side read written
  | true => exact odd_store_get side read written

/-- Membership of the single actual store slot, with its original tile kind
and mode retained in the existential witness. -/
theorem cbp_store_mem (side : Fin 4) (odd read written : Bool) :
    ∃ slot ∈ (cbpData side odd).slots read written,
      slot.1 = pos 2 (if written then 17 else 19) 0 := by
  have h := cbp_store_get side odd read written
  cases hslot : ((cbpData side odd).slots read written)[(if odd then 36 else 34) -
      (if read then 4 else 0) - (if written then 2 else 0)]? with
  | none =>
    rw [hslot] at h
    cases h
  | some slot =>
    refine ⟨slot, List.mem_of_getElem? hslot, ?_⟩
    rw [hslot] at h
    exact Option.some.inj h

/-- The inherited CBP output prefix has exactly the current column length. -/
theorem cbpColumn_prefix_length {side : Fin 4} {odd : Bool} {start : Nat}
    {word : List Bool} {column : Fin word.length}
    (trace : CbpColumn side odd start word column) :
    trace.writtenPrefix.length = column.val := by
  rw [trace.path.length, List.length_take,
    Nat.min_eq_left (Nat.le_of_lt column.isLt)]

/-- A completed source column's existing output-prefix relation identifies
the bit in the final output. Chronology must establish the prefix relation. -/
theorem cbpColumn_written_of_prefix {side : Fin 4} {odd : Bool} {start : Nat}
    {word : List Bool} {column : Fin word.length}
    (trace : CbpColumn side odd start word column) (output : List Bool)
    (writtenPrefixProof : trace.writtenPrefix ++ [trace.row.bp] <+: output) :
    output[column.val]? = some trace.row.bp := by
  have plen := cbpColumn_prefix_length trace
  obtain ⟨tail, ht⟩ := writtenPrefixProof
  rw [← ht, List.getElem?_append_left (by simp [plen]),
    List.getElem?_append_right (le_of_eq plen), plen, Nat.sub_self]
  rfl

end

end Tile.Construction.Passes.Cbp.NonzeroCbpReadGeometry

set_option autoImplicit false

namespace Tile.Construction.Passes.Cbp.NonzeroCbpReadCover

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

open Tile.Construction.Passes.Cbp.MaterialStep

open Tile.Construction.Tower.BlockedOccupied Tile.Construction.Passes.Out.OutgoingSource

noncomputable section

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}

variable {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

end

end Tile.Construction.Passes.Cbp.NonzeroCbpReadCover

set_option autoImplicit false

namespace Tile.Construction.Passes.Cbp.NonzeroCbpReadCover

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

open Tile.Construction.Passes.Cbp.MaterialStep

open Tile.Construction.Tower.BlockedOccupied Tile.Construction.Passes.Out.OutgoingSource

noncomputable section

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}

variable {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

end

end Tile.Construction.Passes.Cbp.NonzeroCbpReadCover

set_option autoImplicit false

namespace Tile.Construction.Passes.Cbp.NonzeroCbpReadCover

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

open Tile.Construction.Passes.Cbp.MaterialStep

open Tile.Construction.Passes.Out.OutgoingSource

noncomputable section

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

end

end Tile.Construction.Passes.Cbp.NonzeroCbpReadCover



end

-- source: Tile.Construction.Select.PhaseZeroReturnCover
section

set_option autoImplicit false

namespace Tile.Construction.Select.PhaseZeroReturnCover

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

open Tile.Construction.Tower.BlockedOccupied

open Tile.Construction.Passes.Out.OutgoingSource (EntryRef)

noncomputable section

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

end

end Tile.Construction.Select.PhaseZeroReturnCover

namespace Tile.Construction.Select.ReturnGuardGeometry

open Tile.ATAM Tile.Geometry

open Tile.Checker.TreeStock (pos)

open Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Passes.Out.BtermLiftJ

noncomputable section

/-- Literal source-origin arithmetic, with the valid-column bound retained. -/
theorem columnOrigin_eq (length column : Nat) (hcol : column < length) :
    columnOrigin length column = pos (32 * (column : Int)) 0 0 := by
  have hsub : (length - 1 - column : Nat) + column = length - 1 :=
    Nat.sub_add_cancel (by omega)
  have hi : ((length - 1 - column : Nat) : Int) + (column : Int) =
      ((length - 1 : Nat) : Int) := by exact_mod_cast hsub
  funext axis
  fin_cases axis <;>
    simp [columnOrigin, stationOrigin, Position.translate,
      Tile.Construction.Passes.Driver.Driver.origin_apply,
          Tile.Construction.Passes.Delay.Driver.driver, pos] <;> omega

end

end Tile.Construction.Select.ReturnGuardGeometry

namespace Tile.Construction.Select.PhaseZeroReturnCover

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Checker.TreeStock (pos)

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

open Tile.Construction.Passes.Cbp.MaterialStep

open Tile.Construction.Passes.Out.OutgoingSource

noncomputable section

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

end

end Tile.Construction.Select.PhaseZeroReturnCover



end

-- source: Tile.Construction.Passes.Tdn.IncomingReadCover
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdn.IndexedWriters

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

open Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

open Tile.Construction.Passes.Cbp.MaterialStep

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}
  {finish : (Tile.Construction.Tower.History.simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

end Tile.Construction.Passes.Tdn.IndexedWriters

namespace Tile.Construction.Passes.Tdn.IncomingReadGeometry

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

open Tile.Checker.TreeStock (pos)

noncomputable section

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}

/-- Existing native template membership, transported by template_source only. -/
theorem source_key_mem (pass : Fin 12) (parity bit : Bool) :
    (Tile.Construction.Native.KeyParams.keySourceCell bit, stationKey pass parity bit) ∈
      Tile.Construction.Passes.Tdn.StructJ.srcStation pass parity bit := by
  have member := Tile.Construction.Passes.Tdn.StructJ.key_mem_template
      (Tile.Construction.Passes.Lift.Lift1J.relabel Tile.Construction.Passes.Tdn.StructJ.spellG)
    pass parity 0 bit
  rw [Tile.Construction.Passes.Tdn.StructJ.template_source] at member
  simpa [stationKey, translateMove, Position.translate] using member

theorem stationReadMove_mem (word : WordVersion) (pass : Fin 12) (parity : Bool)
    (column : Fin word.bits.length) (turn : Fin 4) :
    stationReadMove word pass parity column turn ∈
      (SourcePiece.tdnStation word pass parity column).moves turn := by
  unfold SourcePiece.moves shiftMoves stationReadMove
  apply List.mem_map.mpr
  refine ⟨(Position.translate (columnOrigin word.bits.length column.val)
      (Tile.Construction.Native.KeyParams.keySourceCell (word.bits.get column)),
    stationKey pass parity (word.bits.get column)), ?_, rfl⟩
  exact List.mem_map.mpr ⟨_, source_key_mem pass parity (word.bits.get column), rfl⟩

/-- A genuine source-list ordinal, retaining equality of the complete move. -/
theorem stationReadMove_index (word : WordVersion) (pass : Fin 12) (parity : Bool)
    (column : Fin word.bits.length) (turn : Fin 4) :
    ∃ index : Fin ((SourcePiece.tdnStation word pass parity column).moves turn).length,
      ((SourcePiece.tdnStation word pass parity column).moves turn).get index =
        stationReadMove word pass parity column turn :=
  List.mem_iff_get.mp (stationReadMove_mem word pass parity column turn)

end

end Tile.Construction.Passes.Tdn.IncomingReadGeometry

namespace Tile.Construction.Passes.Tdn.IncomingReadCover

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

open Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

open Tile.Construction.Passes.Cbp.MaterialStep

open Tile.Construction.Passes.Tdn.IncomingReadGeometry

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}
  {finish : (Tile.Construction.Tower.History.simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

end Tile.Construction.Passes.Tdn.IncomingReadCover



end

-- source: Tile.Construction.Passes.Fan.OutgoingExitCapCover
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.OutgoingExitCapCover

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Checker.TreeStock (pos)

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

open Tile.Construction.Passes.Cbp.MaterialStep

open Tile.Construction.Passes.Out.OutgoingSource Tile.Construction.Tower.BlockedOccupied

noncomputable section

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}

/-- The exact root, live proof, bay, word, run kind and frame come from
the actual Dispatch.OutgoingJoin. No arbitrary bay can be substituted. -/
theorem fan_outgoing_join_data {gate : Dispatch.Occurrence} {after : Occurrence}
    (edge : Dispatch.OutgoingSuccessor gate after) :
    ∃ (root : Dispatch.Root) (live : root.fanFinalState = .done) (bay : Fin 3),
      gate.source = .fanGate root live bay ∧
      after.source.context.word = root.bayWord bay gate.parent ∧
      after.source.context.kind = .out root.side (!root.fanParity) ∧
      after.frame = root.bayFrame bay := by
  have join := edge.graph
  unfold Dispatch.OutgoingJoin at join
  split at join
  next root live bay word side odd column trace parentSource childSource =>
    obtain ⟨wordEq, sideEq, oddEq, _, _, frameEq, _, _⟩ := join
    refine ⟨root, live, bay, parentSource, ?_, ?_, frameEq⟩
    · rw [childSource]
      exact wordEq
    · rw [childSource]
      change RunKind.out side odd = _
      rw [sideEq, oddEq]
  · exact join.elim

/-- The fanGate list is a singleton, so there is no serial gate ancestry. -/
theorem fanGate_index_zero (gate : Dispatch.Occurrence) (root : Dispatch.Root)
    (live : root.fanFinalState = .done) (bay : Fin 3)
    (piece : gate.source = .fanGate root live bay) : gate.index.val = 0 := by
  have length : gate.source.moves.length = 1 := by
    rw [piece]
    rfl
  have bound := gate.index.isLt
  omega

/-- A literal FAN gate has exactly the corresponding interior trunk fork
as source predecessor. This does not say that the entire head completed. -/
theorem fanGate_predecessor {before gate : Dispatch.Occurrence}
    (root : Dispatch.Root) (live : root.fanFinalState = .done) (bay : Fin 3)
    (piece : gate.source = .fanGate root live bay)
    (edge : Dispatch.SourceSuccessor before gate) :
    before.source = .fanHead root live ∧
      ∃ i : Fin (Tile.Construction.Passes.Fan.Route.headPoints (-1)).length,
        before.index.val = i.val ∧
        Tile.Construction.Passes.Fan.Route.forkBay (-1)
          (Tile.Construction.Passes.Fan.Route.point (Tile.Construction.Passes.Fan.Route.headPoints
              (-1)) i) = some bay := by
  have first := fanGate_index_zero gate root live bay piece
  rcases edge.graph with ⟨source, index, choice⟩ | ⟨index, refinement, choice⟩ |
    ⟨join, last, first', choice⟩ | ⟨branch⟩
  · omega
  · omega
  · rw [piece] at join
    have noJoin : ∀ source : Dispatch.SourcePiece,
        ¬ Dispatch.PieceJoin source (.fanGate root live bay) := by
      intro source impossible
      cases impossible
    exact (noJoin before.source join).elim
  · unfold Dispatch.FanBranch at branch
    split at branch
    next old oldLive new newLive actualBay parentSource childSource =>
      rw [piece] at childSource
      cases childSource
      obtain ⟨sameRoot, _, i, index, fork⟩ := branch
      subst old
      exact ⟨parentSource, i, index, fork⟩
    · exact branch.elim

/-- The only whole-piece source seam into a FAN head is its own reset. -/
theorem fanHead_join_reset {source : Dispatch.SourcePiece}
    (root : Dispatch.Root) (live : root.fanFinalState = .done)
    (join : Dispatch.PieceJoin source (.fanHead root live)) :
    source = .fanReset root live := by
  cases join
  rfl

/-- A FAN head occurrence is either serial within the same head, or has
the completed same-root reset as predecessor. -/
theorem fanHead_predecessor {before after : Dispatch.Occurrence}
    (root : Dispatch.Root) (live : root.fanFinalState = .done)
    (piece : after.source = .fanHead root live)
    (edge : Dispatch.SourceSuccessor before after) :
    before.source = .fanHead root live ∨
      before.source = .fanReset root live ∧
      before.index.val + 1 = before.source.moves.length := by
  rcases edge.graph with ⟨source, index, choice⟩ | ⟨index, refinement, choice⟩ |
    ⟨join, last, first, choice⟩ | ⟨branch⟩
  · exact Or.inl (source.trans piece)
  · unfold Dispatch.PendingRefinement at refinement
    split at refinement
    next old p c t new p' c' t' parentSource childSource =>
      rw [piece] at childSource
      cases childSource
    · exact refinement.elim
  · rw [piece] at join
    exact Or.inr ⟨fanHead_join_reset root live join, last⟩
  · unfold Dispatch.FanBranch at branch
    split at branch
    next old oldLive new newLive bay parentSource childSource =>
      rw [piece] at childSource
      cases childSource
    · exact branch.elim

variable {finish : (Tile.Construction.Tower.History.simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

/-- Current EdgeData yields its literal earlier source edge. The right
alternative is the FAN-to-OUT case; the left remains out of this scope. -/
theorem outgoing_actual_parent {raw : RawSkeleton history}
    {c : history.NonseedOccurrence} (prev : Prior history c)
    (reg : AuthRegistration history c) (edgeData : EdgeData (raw := raw) prev reg)
    (after : Occurrence) (registered : reg.source = .outgoing after) :
    (∃ (a : history.NonseedOccurrence) (ha : history.rank a < history.rank c)
        (before : Occurrence),
      (prev a ha).source = .outgoing before ∧ SourceSuccessor before after) ∨
    (∃ (a : history.NonseedOccurrence) (ha : history.rank a < history.rank c)
        (gate : Dispatch.Occurrence),
      (prev a ha).source = .dispatch gate ∧ Dispatch.OutgoingSuccessor gate after) := by
  cases href : (raw.parent c).atom.ref with
  | seed p =>
    have initial := edgeData.2.1 p href
    rw [registered] at initial
    exact (initial : False).elim
  | birth rank =>
    obtain ⟨parent, hp, _, edge⟩ := edgeData.2.2 rank href
    rw [registered] at edge
    generalize hparent : (prev parent hp).source = parentSource at edge
    cases edge with
    | outgoing before after successor =>
      exact Or.inl ⟨parent, hp, before, hparent, successor⟩
    | dispatchOutgoing gate after successor =>
      exact Or.inr ⟨parent, hp, gate, hparent, successor⟩

/-- A registered literal fanGate has an actual earlier registered head
fork. Gate.parent is that very fork's reference, not a chosen bay token. -/
theorem actual_fanGate_head {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) (terminal : history.NonseedOccurrence)
    (ht : history.rank terminal < N) (gate : Dispatch.Occurrence)
    (registered : (T.1 terminal ht).source = .dispatch gate)
    (root : Dispatch.Root) (live : root.fanFinalState = .done) (bay : Fin 3)
    (piece : gate.source = .fanGate root live bay) :
    ∃ (a : history.NonseedOccurrence) (ha : history.rank a < N)
      (head : Dispatch.Occurrence),
      history.rank a < history.rank terminal ∧
      (T.1 a ha).source = .dispatch head ∧
      head.source = .fanHead root live ∧ gate.parent = head.ref ∧
      ∃ i : Fin (Tile.Construction.Passes.Fan.Route.headPoints (-1)).length,
        head.index.val = i.val ∧
        Tile.Construction.Passes.Fan.Route.forkBay (-1)
          (Tile.Construction.Passes.Fan.Route.point (Tile.Construction.Passes.Fan.Route.headPoints
              (-1)) i) = some bay := by
  obtain ⟨-, ⟨-, hseedC, hbirthC⟩, -, -⟩ := T.2 terminal ht
  cases href : (raw.parent terminal).atom.ref with
  | seed p =>
    have initial := hseedC p href
    rw [registered] at initial
    simp only [AuthSource.Initial] at initial
  | birth rank =>
    obtain ⟨parent, hp, _, edge⟩ := hbirthC rank href
    have hpN : history.rank parent < N := lt_trans hp ht
    change AuthSourceEdge (.birth (history.rank terminal))
      (T.1 parent hpN).source (T.1 terminal ht).source at edge
    rw [registered] at edge
    generalize hparent : (T.1 parent hpN).source = parentSource at edge
    cases edge with
    | selectDispatch old choice after oldRoot oldPhase oldColumn oldTrace oldPiece
        body last word sender job version anchor side parity frame zero columnZero first pending =>
      rw [piece] at oldPiece
      cases oldPiece
    | dispatch before after successor =>
      obtain ⟨source, fork⟩ := fanGate_predecessor root live bay piece successor
      exact ⟨parent, hpN, before, hp, hparent, source, successor.parent_eq, fork⟩

/-- Even an interior head fork descends to its completed reset. Strong
rank descent follows actual tower parents; head completion is not used. -/
theorem actual_fanHead_completed_reset {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) :
    ∀ (k : Nat) (terminal : history.NonseedOccurrence) (ht : history.rank terminal < N),
      history.rank terminal = k →
      ∀ (head : Dispatch.Occurrence), (T.1 terminal ht).source = .dispatch head →
      ∀ (root : Dispatch.Root) (live : root.fanFinalState = .done),
        head.source = .fanHead root live →
        ∃ (a : history.NonseedOccurrence) (ha : history.rank a < N)
          (reset : Dispatch.Occurrence),
          history.rank a < history.rank terminal ∧
          (T.1 a ha).source = .dispatch reset ∧
          reset.source = .fanReset root live ∧
          reset.index.val + 1 = reset.source.moves.length := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro terminal ht hk head registered root live piece
    obtain ⟨-, ⟨-, hseedC, hbirthC⟩, -, -⟩ := T.2 terminal ht
    cases href : (raw.parent terminal).atom.ref with
    | seed p =>
      have initial := hseedC p href
      rw [registered] at initial
      simp only [AuthSource.Initial] at initial
    | birth rank =>
      obtain ⟨parent, hp, _, edge⟩ := hbirthC rank href
      have hpN : history.rank parent < N := lt_trans hp ht
      change AuthSourceEdge (.birth (history.rank terminal))
        (T.1 parent hpN).source (T.1 terminal ht).source at edge
      rw [registered] at edge
      generalize hparent : (T.1 parent hpN).source = parentSource at edge
      cases edge with
      | selectDispatch old choice after oldRoot oldPhase oldColumn oldTrace oldPiece
          body last word sender job version anchor side parity frame zero columnZero first
              pending =>
        rw [piece] at oldPiece
        cases oldPiece
      | dispatch before after successor =>
        rcases fanHead_predecessor root live piece successor with same | previous
        · obtain ⟨a, ha, reset, earlier, hreg, hsource, hlast⟩ :=
            ih (history.rank parent) (hk ▸ hp) parent hpN rfl before hparent root live same
          exact ⟨a, ha, reset, lt_trans earlier hp, hreg, hsource, hlast⟩
        · obtain ⟨hsource, hlast⟩ := previous
          exact ⟨parent, hpN, before, hp, hparent, hsource, hlast⟩

/-- Physical prefix descent preserves the exact source of any FAN writer.
The statement uses the original FanWriter, not a new writer model. -/
theorem fan_prior_same_source {before after : Dispatch.Occurrence}
    (root : Dispatch.Root) (allowed : FanWriter root after.source)
    (q : Position 3)
    (hq : q ∈ (AuthSource.dispatch (code := code) (hcode := hcode)
      (hseed := hseed) after).prior)
    (edge : Dispatch.SourceSuccessor before after) : before.source = after.source := by
  change q ∈ (after.source.moves.take after.index.val).map
    (fun m => after.frame.place m.1) at hq
  rcases edge.graph with ⟨source, index, choice⟩ | ⟨index, refinement, choice⟩ |
    ⟨join, last, first, choice⟩ | ⟨branch⟩
  · exact source
  · unfold Dispatch.PendingRefinement at refinement
    split at refinement
    next old p c t new p' c' t' parentSource childSource =>
      rw [childSource] at allowed
      exact (allowed : False).elim
    · exact refinement.elim
  · rw [first] at hq
    exact (take_zero_map hq).elim
  · rw [fanBranch_first branch] at hq
    exact (take_zero_map hq).elim

/-- Every literal prior cell has an actual earlier writer in the exact
same FAN source. This is a prefix producer, not final strip coverage. -/
theorem fan_prior_writer {raw : RawSkeleton history} {N : Nat} (T : Tower raw N) :
    ∀ (k : Nat) (terminal : history.NonseedOccurrence) (ht : history.rank terminal < N),
      history.rank terminal = k →
      ∀ (final : Dispatch.Occurrence), (T.1 terminal ht).source = .dispatch final →
      ∀ (root : Dispatch.Root), FanWriter root final.source →
      ∀ q ∈ (AuthSource.dispatch (code := code) (hcode := hcode)
        (hseed := hseed) final).prior,
      ∃ (a : history.NonseedOccurrence) (ha : history.rank a < N)
        (writer : Dispatch.Occurrence),
        history.rank a < history.rank terminal ∧
        (T.1 a ha).source = .dispatch writer ∧
        writer.source = final.source ∧ writer.position = q := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro terminal ht hk final registered root allowed q hq
    obtain ⟨-, ⟨-, hseedC, hbirthC⟩, -, -⟩ := T.2 terminal ht
    cases href : (raw.parent terminal).atom.ref with
    | seed p =>
      have initial := hseedC p href
      rw [registered] at initial
      simp only [AuthSource.Initial] at initial
    | birth rank =>
      obtain ⟨parent, hp, _, edge⟩ := hbirthC rank href
      have hpN : history.rank parent < N := lt_trans hp ht
      change AuthSourceEdge (.birth (history.rank terminal))
        (T.1 parent hpN).source (T.1 terminal ht).source at edge
      rw [registered] at edge
      generalize hparent : (T.1 parent hpN).source = parentSource at edge
      cases edge with
      | selectDispatch old choice after oldRoot oldPhase oldColumn oldTrace oldPiece
          body last word sender job version anchor side parity frame zero columnZero first
              pending =>
        rw [oldPiece] at allowed
        exact (allowed : False).elim
      | dispatch before after successor =>
        have same := fan_prior_same_source root allowed q hq successor
        have beforeAllowed : FanWriter root before.source := same.symm ▸ allowed
        rcases dispatch_prior_step successor hq with prior | site
        · obtain ⟨a, ha, writer, earlier, hreg, hsource, hsite⟩ :=
            ih (history.rank parent) (hk ▸ hp) parent hpN rfl before hparent
              root beforeAllowed q prior
          exact ⟨a, ha, writer, lt_trans earlier hp, hreg, hsource.trans same, hsite⟩
        · exact ⟨parent, hpN, before, hp, hparent, same, site.symm⟩

/-- At a completed literal FAN source, every listed source cell has an
actual same-source writer no later than the terminal registration. -/
theorem completed_fan_writer {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) (terminal : history.NonseedOccurrence) (ht : history.rank terminal < N)
    (final : Dispatch.Occurrence) (registered : (T.1 terminal ht).source = .dispatch final)
    (root : Dispatch.Root) (allowed : FanWriter root final.source)
    (last : final.index.val + 1 = final.source.moves.length)
    (q : Position 3)
    (listed : q ∈ final.source.moves.map (fun m => final.frame.place m.1)) :
    ∃ (a : history.NonseedOccurrence) (ha : history.rank a < N)
      (writer : Dispatch.Occurrence),
      history.rank a ≤ history.rank terminal ∧
      (T.1 a ha).source = .dispatch writer ∧
      writer.source = final.source ∧ writer.position = q := by
  have prefixMember : q ∈ (final.source.moves.take (final.index.val + 1)).map
      (fun m => final.frame.place m.1) := by
    rw [last, List.take_length]
    exact listed
  rcases prefix_step final.index.isLt prefixMember with prior | current
  · obtain ⟨a, ha, writer, earlier, hreg, hsource, hsite⟩ :=
      fan_prior_writer T (history.rank terminal) terminal ht rfl final registered
        root allowed q prior
    exact ⟨a, ha, writer, earlier.le, hreg, hsource, hsite⟩
  · exact ⟨terminal, ht, final, le_rfl, registered, rfl, current.symm⟩

end

end Tile.Construction.Passes.Fan.OutgoingExitCapCover

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.OutgoingCoordinates

open Tile.ATAM Tile.Geometry

open Tile.Checker.TreeStock (pos)

open Tile.Construction.Passes.Out.OutgoingSource

/-- The literal FAN transducer writes one output triple per input bit. -/
theorem fanRun_length (state : Tile.Construction.Passes.Fan.Core.State) (bits : List Bool) :
    (Tile.Construction.Passes.Fan.StructuralWord.fanRun state bits).1.length = bits.length :=
  Tile.Construction.Passes.Out.OutgoingEnvelope.fanRun_length state bits

/-- Bay projection changes the bits and anchor but preserves the actual length. -/
theorem bayWord_length (root : Dispatch.Root) (bay : Fin 3) (fork : EntryRef) :
    (root.bayWord bay fork).bits.length = root.fanWord.bits.length := by
  simp only [Dispatch.Root.bayWord, WordVersion.write, List.length_map, fanRun_length]

theorem fanWord_nonempty (root : Dispatch.Root) : 0 < root.fanWord.bits.length := by
  simp [Dispatch.Root.fanWord, Dispatch.Root.rawPhaseWord]

/-- Source-origin arithmetic at a valid forward column. -/
theorem columnOrigin_eq (length column : Nat) (bound : column < length) :
    columnOrigin length column = pos (32 * (column : Int)) 0 0 :=
  Tile.Construction.Select.ReturnGuardGeometry.columnOrigin_eq length column bound

/-- The stop is the bay's head-route corner, before its corresponding fork. -/
theorem bay_stop_coordinate (root : Dispatch.Root) (bay : Fin 3) :
    (root.bayFrame bay).place (pos (-1) 8 4) =
      root.fanFrame.place (pos (-1) 25 (Tile.Construction.Passes.Fan.Core.bayZ bay + 4)) := by
  change (root.fanFrame.shift (pos 0 17 (Tile.Construction.Passes.Fan.Core.bayZ bay))).place _ = _
  rw [Tile.Construction.Tower.PredCell.shift_place]
  congr 1
  funext axis
  fin_cases axis <;> simp [Position.translate, pos, Matrix.vecHead, Matrix.vecTail]

end Tile.Construction.Passes.Fan.OutgoingCoordinates

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.OutgoingExitCapGeometry

open Tile.ATAM Tile.Geometry

open Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (pos xm)

open Tile.Construction.Passes.Out.OutgoingSource Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

open Tile.Construction.Passes.Fan.OutgoingCoordinates

open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.Route

theorem mem_of_drop_one {α : Type} {q : α} (xs : List α)
    (member : q ∈ xs.drop 1) : q ∈ xs := by
  cases xs with
  | nil => exact member
  | cons a xs => exact List.mem_cons_of_mem a member

/-- Adding source corners preserves membership strictly after the first
polyline point. No axis segment or interpolated route is evaluated. -/
theorem polyline_drop_prefix (before : List Pt) (a : Pt) (rest : List Pt)
    (q : Pt) (member : q ∈ (polyline (a :: rest)).drop 1) :
    q ∈ (polyline (before ++ a :: rest)).drop 1 := by
  induction before with
  | nil => exact member
  | cons p before ih =>
    cases before with
    | nil =>
      change q ∈ axisSegment p a ++ (polyline (a :: rest)).drop 1
      exact List.mem_append_right _ ih
    | cons b bs =>
      change q ∈ axisSegment p b ++
        (polyline (b :: (bs ++ a :: rest))).drop 1
      exact List.mem_append_right _ ih

theorem polyline_segment_member (before : List Pt) (a b : Pt)
    (after : List Pt) (q : Pt) (member : q ∈ axisSegment a b) :
    q ∈ polyline (before ++ a :: b :: after) := by
  have localMember : q ∈ (polyline (a :: b :: after)).drop 1 := by
    change q ∈ axisSegment a b ++ (polyline (b :: after)).drop 1
    exact List.mem_append_left _ member
  exact mem_of_drop_one _ (polyline_drop_prefix before a (b :: after) q localMember)

theorem horizontal_endpoint_member (x y z : Int) :
    (x, y, z) ∈ axisSegment (x - 1, y, z) (x, y, z) := by
  have difference : x - (x - 1) = 1 := by omega
  simp [axisSegment, difference]

/-- Each guard is the endpoint of a one-step horizontal edge in the
original corner grammar. The projections inspect only corner ordinals:
bay 0 uses 5, bay 1 uses 9/10, bay 2 uses 13/15 (middle/first).
They do not inspect the interpolated lowerPoints or any stock. -/
theorem lower_guard_corner_edge (first : Bool) (bay : Fin 3) (x : Int) :
    ∃ before after : List Pt,
      lowerCorners first x = before ++
        (x - 1, (if first then 18 else 19),
          bayZ bay + (if first then 1 else 0)) ::
        (x, (if first then 18 else 19),
          bayZ bay + (if first then 1 else 0)) :: after := by
  fin_cases bay
  · cases first
    · exact ⟨(lowerCorners false x).take 5, (lowerCorners false x).drop 7, rfl⟩
    · exact ⟨(lowerCorners true x).take 5, (lowerCorners true x).drop 7, rfl⟩
  · cases first
    · exact ⟨(lowerCorners false x).take 9, (lowerCorners false x).drop 11, rfl⟩
    · exact ⟨(lowerCorners true x).take 10, (lowerCorners true x).drop 12, rfl⟩
  · cases first
    · exact ⟨(lowerCorners false x).take 13, (lowerCorners false x).drop 15, rfl⟩
    · exact ⟨(lowerCorners true x).take 15, (lowerCorners true x).drop 17, rfl⟩

theorem lower_guard_point_member (first : Bool) (bay : Fin 3) (x : Int) :
    (x, (if first then 18 else 19), bayZ bay + (if first then 1 else 0)) ∈
      lowerPoints first x := by
  obtain ⟨before, after, decomposition⟩ := lower_guard_corner_edge first bay x
  unfold lowerPoints
  rw [decomposition]
  exact polyline_segment_member before _ _ after _
    (horizontal_endpoint_member x _ _)

/-- Membership is lifted through the actual source serialPiece, retaining
its complete tile, rather than choosing a tile by a physical site. -/
theorem lower_guard_move_member (parity first : Bool) (bay : Fin 3) (x : Int) :
    ∃ tile : PhysicalTile 3 Label,
      (pos x (if first then 18 else 19) (bayZ bay + (if first then 1 else 0)), tile) ∈
        lowerPiece parity first x := by
  obtain ⟨i, pointEq⟩ := List.mem_iff_get.mp (lower_guard_point_member first bay x)
  change point (lowerPoints first x) i =
    (x, (if first then 18 else 19), bayZ bay + (if first then 1 else 0)) at pointEq
  refine ⟨serialTile (lowerPoints first x) (x,8,5)
    (.route parity (.lowerStart first)) (fun k => .route parity (.lowerEdge first k))
    (some (xm, .west parity .entrance)) i, ?_⟩
  unfold lowerPiece serialPiece
  refine List.mem_map.mpr ⟨i, List.mem_finRange i, ?_⟩
  dsimp only
  rw [pointEq]

/-- The actual reset contains the guard at the requested forward column.
Reverse-range membership selects that same column; the finality flag is
the original decide(i+1=length), not a manufactured segment annotation. -/
theorem fanReset_guard_local_member (root : Dispatch.Root)
    (live : root.fanFinalState = .done) (bay : Fin 3)
    (column : Fin root.fanWord.bits.length) :
    pos (32 * (column.val : Int) + 31)
        (if decide (column.val + 1 = root.fanWord.bits.length) then 18 else 19)
        (bayZ bay + (if decide (column.val + 1 = root.fanWord.bits.length) then 1 else 0)) ∈
      (Dispatch.SourcePiece.fanReset root live).moves.map Prod.fst := by
  let first := lastColumn root.fanWord.bits.length column.val
  let x := routeColumn (column.val + 1)
  obtain ⟨tile, lowerMember⟩ := lower_guard_move_member root.fanParity first bay x
  have segmentMember :
      (pos x (if first then 18 else 19) (bayZ bay + (if first then 1 else 0)), tile) ∈
        segmentPiece root.fanParity first (column.val + 1) := by
    exact List.mem_append_left _
      (List.mem_append_left _ lowerMember)
  have rangeMember : column.val ∈ (List.range root.fanWord.bits.length).reverse := by
    simpa only [List.mem_reverse, List.mem_range] using column.isLt
  have rawMember :
      (pos x (if first then 18 else 19) (bayZ bay + (if first then 1 else 0)), tile) ∈
        Tile.Construction.Passes.Fan.Route.tailPiece root.fanParity
            (32 * ((root.fanWord.bits.length - 1 : Nat) : Int) + 31) ++
          [(pos (32 * ((root.fanWord.bits.length - 1 : Nat) : Int) + 31) 8 5,
            Tile.Construction.Passes.Fan.Route.tailForkTile root.fanParity)] ++
          ((List.range root.fanWord.bits.length).reverse.flatMap fun i =>
            segmentPiece root.fanParity (decide (i + 1 = root.fanWord.bits.length)) (i + 1)) := by
    exact List.mem_append_right _
      (List.mem_flatMap.mpr ⟨column.val, rangeMember, segmentMember⟩)
  have xeq : x = 32 * (column.val : Int) + 31 := by
    dsimp only [x, routeColumn]
    push_cast
    omega
  change _ ∈ (Dispatch.fanReset root.side root.fanParity root.fanWord.bits.length).map Prod.fst
  unfold Dispatch.fanReset
  refine List.mem_map.mpr ⟨
    (pos x (if first then 18 else 19) (bayZ bay + (if first then 1 else 0)),
      Dispatch.fanTile root.side tile),
    List.mem_map.mpr ⟨
      (pos x (if first then 18 else 19) (bayZ bay + (if first then 1 else 0)), tile),
      rawMember, rfl⟩, ?_⟩
  dsimp only [Prod.fst]
  rw [xeq]

theorem bay_exit_coordinate (root : Dispatch.Root) (bay : Fin 3) (fork : EntryRef)
    (column : Fin (root.bayWord bay fork).bits.length) :
    (root.bayFrame bay).place
        (Position.translate (columnOrigin (root.bayWord bay fork).bits.length column.val)
          (Tile.Construction.Passes.Delay.Driver.exitGuard
            (decide (column.val + 1 = (root.bayWord bay fork).bits.length)))) =
      root.fanFrame.place
        (pos (32 * (column.val : Int) + 31)
          (if decide (column.val + 1 = (root.bayWord bay fork).bits.length) then 18 else 19)
          (bayZ bay +
            (if decide (column.val + 1 = (root.bayWord bay fork).bits.length) then 1 else 0))) := by
  rw [columnOrigin_eq _ _ column.isLt]
  change (root.fanFrame.shift (pos 0 17 (bayZ bay))).place _ = _
  rw [Tile.Construction.Tower.PredCell.shift_place]
  congr 1
  cases flag : decide (column.val + 1 = (root.bayWord bay fork).bits.length) <;>
    funext axis <;> fin_cases axis <;>
    simp [Tile.Construction.Passes.Delay.Driver.exitGuard, flag, Position.translate,
      pos, Matrix.vecHead, Matrix.vecTail]

theorem bay_exit_reset_member (root : Dispatch.Root)
    (live : root.fanFinalState = .done) (bay : Fin 3) (fork : EntryRef)
    (column : Fin (root.bayWord bay fork).bits.length) :
    (root.bayFrame bay).place
        (Position.translate (columnOrigin (root.bayWord bay fork).bits.length column.val)
          (Tile.Construction.Passes.Delay.Driver.exitGuard
            (decide (column.val + 1 = (root.bayWord bay fork).bits.length)))) ∈
      (Dispatch.SourcePiece.fanReset root live).moves.map
        (fun m => root.fanFrame.place m.1) := by
  let fanColumn : Fin root.fanWord.bits.length :=
    ⟨column.val, by simpa only [bayWord_length] using column.isLt⟩
  have member := fanReset_guard_local_member root live bay fanColumn
  have placed := List.mem_map_of_mem (f := root.fanFrame.place) member
  rw [bay_exit_coordinate]
  simpa only [fanColumn, bayWord_length, List.map_map, Function.comp_def] using placed

theorem bay_cap_reset_member (root : Dispatch.Root)
    (live : root.fanFinalState = .done) (bay : Fin 3) (fork : EntryRef) :
    (root.bayFrame bay).place
        (Position.translate
          (columnOrigin (root.bayWord bay fork).bits.length
            ((root.bayWord bay fork).bits.length - 1)) (pos 31 1 1)) ∈
      (Dispatch.SourcePiece.fanReset root live).moves.map
        (fun m => root.fanFrame.place m.1) := by
  have positive : 0 < (root.bayWord bay fork).bits.length := by
    rw [bayWord_length]
    exact fanWord_nonempty root
  let column : Fin (root.bayWord bay fork).bits.length :=
    ⟨(root.bayWord bay fork).bits.length - 1, by omega⟩
  have final : decide (column.val + 1 = (root.bayWord bay fork).bits.length) = true := by
    have last : column.val + 1 = (root.bayWord bay fork).bits.length := by
      change (root.bayWord bay fork).bits.length - 1 + 1 = _
      omega
    simp [last]
  have member := bay_exit_reset_member root live bay fork column
  simpa only [final, Tile.Construction.Passes.Delay.Driver.exitGuard, ↓reduceIte] using member

/-- Exact unchanged strip positions, with no writer or membership premise
added to the eventual actual-entry cover. -/
theorem bay_exit_cap_reset_member (root : Dispatch.Root)
    (live : root.fanFinalState = .done) (bay : Fin 3) (fork : EntryRef)
    (need : Need) (member : need ∈ strip (root.bayWord bay fork) (root.bayFrame bay))
    (kind : match need.kind with | .exit _ _ | .cap => True | _ => False) :
    need.position ∈ (Dispatch.SourcePiece.fanReset root live).moves.map
      (fun m => root.fanFrame.place m.1) := by
  simp only [strip] at member
  rcases List.mem_append.mp member with member | member
  · obtain ⟨column, _, atColumn⟩ := List.mem_flatMap.mp member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at atColumn
    rcases atColumn with rfl | rfl
    · exact kind.elim
    · exact bay_exit_reset_member root live bay fork column
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl
    · exact bay_cap_reset_member root live bay fork
    · exact kind.elim
    · exact kind.elim

end Tile.Construction.Passes.Fan.OutgoingExitCapGeometry

set_option autoImplicit false



end

-- source: Tile.Construction.Arm.Parents
section

set_option autoImplicit false

namespace Tile.Construction.Arm.Parents

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Checker.FiniteSingletonTrace (PhysicalMove PhysicalTile)

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame StringMove SourcePiece WordVersion Engine bitRun plainTile)

open Tile.Construction.Intake.DeliveryLinks (Move SLink Serial Linked)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root CbpExit)

open Tile.Construction.Select.PrefixEffect (OutputPath)

open Tile.Construction.Select.Tail

open Tile.Construction.Intake.DeliveryMoves (placed)

noncomputable section

namespace Travel

open Tile.Construction.Passes.Lift.PaintChain

open Tile.Checker.TreeStock (pos xm xp ym yp zm zp)

open Tile.Construction.Family.SelectKeyedRoute (Port tailStep)

open Tile.Construction.Passes.Lift.Lift1J (relabel relabelMove relabel_relabel)

/-- The original station begins with its literal reader LU. -/
theorem station_head (p : Tile.Construction.Travel.J.Parity)
    (s : Tile.Construction.Travel.TrvControl.State) (b : Bool) :
    (Tile.Construction.Travel.TrvStation.stationPiece p s b).head?=
      some (pos (-1) 1 1,Tile.Construction.Travel.TrvReader.readerTile p s b .lu) := by
  simp only [Tile.Construction.Travel.TrvStation.stationPiece,
      Tile.Construction.Travel.TrvStation.nativeStationPiece,
    Tile.Construction.Travel.TrvReader.readerPiece, List.map_cons, List.cons_append,
        List.head?_cons,
    Tile.Construction.Travel.TrvReader.readerPos]

end Travel

/-- The exact first full tile of a placed source station. -/
theorem travelStation_head (w : WordVersion) (p : Tile.Construction.Passes.Delay.Control.Parity)
    (mode : Tile.Construction.Travel.TrvKey.Mode) (c : Fin w.bits.length) (f : NativeFrame) :
    (placed f ((SourcePiece.travelStation w p mode c).moves f.turn)).head?=
      some (f.place (Position.translate (Tile.Construction.Passes.Out.OutgoingSource.columnOrigin
          w.bits.length c.val)
          (Tile.Checker.TreeStock.pos (-1) 1 1)),
        plainTile f.turn (Tile.Construction.Travel.TrvReader.readerTile p
          (Engine.stateAt (.travel mode) w.bits c.val) (w.bits[c.val]'c.isLt) .lu)) := by
  simp only [SourcePiece.moves,Tile.Construction.Passes.Out.OutgoingSource.shiftMoves,placed,
      List.head?_map]
  rw [Travel.station_head p (Engine.stateAt (.travel mode) w.bits c.val) (w.bits[c.val]'c.isLt)]
  rfl

/-- The last actual finite-range index, without unfolding its payload. -/
theorem finRange_last {n : Nat} (hn : 0 < n) :
    (List.finRange n).getLast?=some (⟨n-1,by omega⟩ : Fin n) := by
  cases n with
  | zero => omega
  | succ n =>
    rw [List.finRange_succ_last]
    simp only [List.getLast?_append,List.getLast?_singleton,Option.some_or,Option.some.injEq]
    exact Fin.ext (by simp)

namespace NegativeShear

open Tile.Checker.TreeStock (pos yp ym zp zm)

end NegativeShear

end

end Tile.Construction.Arm.Parents



end

-- source: Tile.Construction.Passes.Delay.HandoffEntry
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.HandoffEntry

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Checker.TreeStock (pos zm zp)

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Out.OutgoingSource

noncomputable section

theorem delta_phase (s : DState) (b : Bool) :
    statePhase (delta s b).2 = statePhase s := by
  rcases s with ⟨v,hv⟩
  cases v <;> rfl

theorem run_phase (s : DState) : ∀ w,
    statePhase (Tile.Construction.Passes.Delay.Word.run s w).2 = statePhase s
  | [] => rfl
  | b::w => (run_phase (delta s b).2 w).trans (delta_phase s b)

theorem start_phase (ph : Nat) (first : Bool) :
    statePhase (startOf ph first) = ph%32 := by
  unfold startOf
  dsimp only
  split <;> rfl

theorem passStart_phase (g : Nat) :
    statePhase (Tile.Construction.Passes.Delay.Word.passStart g) = g%32 := by
  by_cases hg : g=0
  · subst g
    exact start_phase 0 true
  · simp only [Tile.Construction.Passes.Delay.Word.passStart,hg,if_false]
    rw [start_phase,Nat.mod_mod]

/-- Final deposits pass the original suppression guard, so their held bit
is true and their first-output flag is false. No header-word premise. -/
theorem key_final_fields (s : DState) (ph : Nat) (bit first : Bool)
    (hk : keyOf s=.deposit ph bit first true) :
    bit=true ∧ first=false ∧ ph=statePhase s ∧
      Tile.Construction.Passes.Delay.Word.isOutPhase ph=true := by
  rcases s with ⟨v,hv⟩
  cases v with
  | idle q => cases hk
  | output q f held seen =>
    cases f <;> cases held <;> cases seen <;>
      simp_all [keyOf,statePhase,Tile.Construction.Passes.Delay.Word.isOutPhase,q.isLt]
    obtain ⟨rfl,_,_⟩ := hk
    refine ⟨q.isLt,?_⟩
    simpa only [valid,Bool.not_false,Bool.true_or,Bool.and_true] using hv

/-- Exact control data of every final original DELAY key, including
arbitrary malformed words and generations. -/
theorem final_key_data (run : DelayRun) (ph : Nat) (bit first : Bool)
    (hk : run.key=.deposit ph bit first true) :
    bit=true ∧ first=false ∧ ph=run.generation%32 ∧
      Tile.Construction.Passes.Delay.Word.isOutPhase (run.generation%32)=true := by
  have hk' := hk
  rw [Tile.Construction.Passes.Delay.Generation.run_key_eq] at hk'
  change keyOf (Tile.Construction.Passes.Delay.Word.run
    (Tile.Construction.Passes.Delay.Word.passStart run.generation)
    (Tile.Construction.Passes.Delay.Word.stageRow run.original.bits run.generation)).2 = _ at hk'
  have hf := key_final_fields _ ph bit first hk'
  have hp := (run_phase (Tile.Construction.Passes.Delay.Word.passStart run.generation)
    (Tile.Construction.Passes.Delay.Word.stageRow run.original.bits run.generation)).trans
      (passStart_phase run.generation)
  have hph := hf.2.2.1.trans hp
  exact ⟨hf.1,hf.2.1,hph,hph ▸ hf.2.2.2⟩

/-- The actual source target preserves the original word and turned frame.
Its context alone does not assert which child source constructor occurs. -/
theorem final_target (before after : Occurrence) (run : DelayRun)
    (dep : ∃ ph bit first final, run.key=.deposit ph bit first final)
    (ph : Nat) (bit first : Bool)
    (hk : run.key=.deposit ph bit first true)
    (hsource : before.source=.delayNew run dep)
    (htarget : before.source.handoff before.frame=
      some (.outgoing after.source.context after.frame)) :
    before.frame=run.frame ∧
    after.source.context=⟨run.word.write run.original.bits,
      .travel (uniformLaunch run.parity ph)
        (Tile.Construction.Passes.Delay.DepositTravelBoundary.travelMode run.mode)⟩ ∧
    after.frame=run.turnedFrame := by
  have hb := before.frame_eq
  rw [hsource] at hb
  change before.frame=run.frame at hb
  rw [hsource] at htarget
  simp only [SourcePiece.handoff,hk,Option.some.injEq,
    HandoffTarget.outgoing.injEq] at htarget
  exact ⟨hb,htarget.1.symm,htarget.2.symm⟩

/-- An actual outgoing target excludes every nonfinal source key. -/
theorem target_final_key (before after : Occurrence) (run : DelayRun)
    (dep : ∃ ph bit first final, run.key=.deposit ph bit first final)
    (hsource : before.source=.delayNew run dep)
    (htarget : before.source.handoff before.frame=
      some (.outgoing after.source.context after.frame)) :
    ∃ ph bit first,run.key=.deposit ph bit first true := by
  rw [hsource] at htarget
  cases hk : run.key with
  | idle ph => simp [SourcePiece.handoff,hk] at htarget
  | dormant => simp [SourcePiece.handoff,hk] at htarget
  | deposit ph bit first final =>
    cases final with
    | false => simp [SourcePiece.handoff,hk] at htarget
    | true => exact ⟨ph,bit,first,rfl⟩

/-- The actual last fresh tile, with the original repaired full renderer. -/
theorem final_localMove (before : Occurrence) (run : DelayRun)
    (dep : ∃ ph bit first final, run.key=.deposit ph bit first final)
    (ph : Nat) (bit first : Bool)
    (hk : run.key=.deposit ph bit first true)
    (hsource : before.source=.delayNew run dep)
    (hlast : before.index.val+1=(before.source.moves before.frame.turn).length) :
    before.localMove=
      (Position.translate (columnOrigin run.word.bits.length (run.word.bits.length-1))
          (pos 45 (Tile.Construction.Passes.Delay.StructuralRouteGeometry.depositOffset ph+4) 0),
        Tile.Construction.Passes.Delay.DepositRepairStock.newTile (depositParams run dep)
            before.frame.turn
          (Tile.Construction.Passes.Delay.DepositRepairContacts.lastIndex
              (depositParams run dep))) := by
  obtain ⟨hb,hf,_,_⟩ := final_key_data run ph bit first hk
  subst bit
  subst first
  let a := depositParams run dep
  have hka : Tile.Construction.Passes.Delay.DepositRepairStock.key a=.deposit ph true false true :=
      hk
  have hgeo := (Tile.Construction.Passes.Delay.DepositRepairContacts.final_last_geometry a ph hka).1
  have hn : 0<(Tile.Construction.Passes.Delay.DepositRepairStock.newPoints a).length := by
    obtain ⟨rest,hr⟩ := Tile.Construction.Passes.Delay.DepositRepairStock.newPoints_start a
    rw [hr]
    simp
  have hl : (before.source.moves before.frame.turn).getLast?=
      some (Position.translate (columnOrigin run.word.bits.length (run.word.bits.length-1))
          (pos 45 (Tile.Construction.Passes.Delay.StructuralRouteGeometry.depositOffset ph+4) 0),
        Tile.Construction.Passes.Delay.DepositRepairStock.newTile a before.frame.turn
          (Tile.Construction.Passes.Delay.DepositRepairContacts.lastIndex a)) := by
    rw [hsource]
    simp only [SourcePiece.moves,List.getLast?_map]
    rw [Tile.Construction.Arm.Parents.finRange_last hn]
    simp only [Option.map_some]
    change some (_,_) = some (_,_)
    rw [show (⟨(Tile.Construction.Passes.Delay.DepositRepairStock.newPoints a).length-1,by omega⟩ :
      Fin (Tile.Construction.Passes.Delay.DepositRepairStock.newPoints
          a).length)=Tile.Construction.Passes.Delay.DepositRepairContacts.lastIndex a from rfl]
    rw [hgeo]
  exact Tile.Construction.Tower.PredSeams.getElem_of_getLast? _ _ before.index.isLt hlast hl

theorem run_word_length (run : DelayRun) :
    run.word.bits.length=run.original.bits.length :=
  Tile.Construction.Passes.Delay.Word.stageRow_length _ _

theorem column_point (L c : Nat) (hc : c<L) (x y z : Int) :
    Position.translate (columnOrigin L c) (pos x y z)=
      pos (32*(c:Int)+x) y z := by
  rw [Tile.Construction.Passes.Fup.Links.columnOrigin_eq hc]
  funext d
  fin_cases d <;> simp [Position.translate,pos] <;> ring

/-- Cancel the same original entry frame from the two exact source sites.
The recipient is the genuine quarter-turned frame, not a parallel copy. -/
theorem frame_contact_coordinate (run : DelayRun) (ph : Nat) (c : Int)
    (hp : run.frame.place
        (pos (32*(run.original.bits.length:Int)+13)
          (Tile.Construction.Passes.Delay.StructuralRouteGeometry.depositOffset ph+4) 0)=
      run.turnedFrame.place (pos (32*c-1) 1 0)) :
    17*(run.generation:Int)+Tile.Construction.Passes.Delay.StructuralRouteGeometry.depositOffset ph=
      32*((run.original.bits.length:Int)-c)-15 := by
  rcases run with ⟨original,⟨origin,turn⟩,mode,parity,generation⟩
  change 17*(generation:Int)+Tile.Construction.Passes.Delay.StructuralRouteGeometry.depositOffset
      ph=
    32*((original.bits.length:Int)-c)-15
  fin_cases turn <;>
    have hx := congrFun hp 0 <;>
    have hy := congrFun hp 1 <;>
    simp [DelayRun.frame,DelayRun.turnedFrame,NativeFrame.place,
      QuarterTurn.rotatePosition,Tile.Construction.Native.QT.rhoPow,
          Tile.Construction.Native.QT.comp,Tile.Construction.Native.QT.rho,
      Position.translate,pos,Matrix.vecHead,Matrix.vecTail,
      Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] at hx hy <;> omega

theorem final_parent_point (run : DelayRun) (ph : Nat)
    (hL : 0<run.original.bits.length) :
    Position.translate (columnOrigin run.word.bits.length (run.word.bits.length-1))
      (pos 45 (Tile.Construction.Passes.Delay.StructuralRouteGeometry.depositOffset ph+4) 0)=
    pos (32*(run.original.bits.length:Int)+13)
      (Tile.Construction.Passes.Delay.StructuralRouteGeometry.depositOffset ph+4) 0 := by
  rw [run_word_length,column_point _ _ (by omega)]
  have hcast : ((run.original.bits.length-1:Nat):Int)=
      (run.original.bits.length:Int)-1 := Nat.cast_sub (by omega)
  rw [hcast]
  congr 1
  ring

/-- The exact station coordinate equation follows from the original
SourceSuccessor predecessor position. No height equation is assumed. -/
theorem station_contact_coordinate (before after : Occurrence) (run : DelayRun)
    (dep : ∃ ph bit first final, run.key=.deposit ph bit first final)
    (ph : Nat) (bit first : Bool) (hk : run.key=.deposit ph bit first true)
    (hsource : before.source=.delayNew run dep)
    (hsuccessor : SourceSuccessor before after)
    (htarget : before.source.handoff before.frame=
      some (.outgoing after.source.context after.frame))
    (hlast : before.index.val+1=(before.source.moves before.frame.turn).length)
    (hfirst : after.index.val=0)
    (w : WordVersion) (p : Parity) (mode : Tile.Construction.Travel.TrvKey.Mode)
    (c : Fin w.bits.length) (hchild : after.source=.travelStation w p mode c) :
    17*(run.generation:Int)+Tile.Construction.Passes.Delay.StructuralRouteGeometry.depositOffset ph=
      32*((run.original.bits.length:Int)-(c.val:Int))-15 := by
  obtain ⟨hf,hctx,hfr⟩ := final_target before after run dep ph bit first hk hsource htarget
  have hw := congrArg RunContext.word hctx
  rw [hchild] at hw
  change w=run.word.write run.original.bits at hw
  have hb : w.bits=run.original.bits := by rw [hw]; rfl
  have hc : c.val<run.original.bits.length := by rw [←hb]; exact c.isLt
  have hp := hsuccessor.position
  change before.frame.place before.localMove.1=after.frame.place after.predecessorLocal at hp
  rw [final_localMove before run dep ph bit first hk hsource hlast,hf,hfr] at hp
  simp only [Occurrence.predecessorLocal,dif_pos hfirst,hchild,SourcePiece.producer] at hp
  rw [final_parent_point run ph (by omega),column_point _ _ c.isLt] at hp
  exact frame_contact_coordinate run ph c.val hp

/-- A route child's producer has effective column L. Its exact coordinate
would require a negative height below the minimum original deposit offset. -/
theorem route_contact_false (before after : Occurrence) (run : DelayRun)
    (dep : ∃ ph bit first final, run.key=.deposit ph bit first final)
    (ph : Nat) (bit first : Bool) (hk : run.key=.deposit ph bit first true)
    (hsource : before.source=.delayNew run dep)
    (hsuccessor : SourceSuccessor before after)
    (htarget : before.source.handoff before.frame=
      some (.outgoing after.source.context after.frame))
    (hlast : before.index.val+1=(before.source.moves before.frame.turn).length)
    (hfirst : after.index.val=0)
    (w : WordVersion) (p : Parity) (mode : Tile.Construction.Travel.TrvKey.Mode)
    (key : Tile.Construction.Travel.TrvKey.Key)
    (live : Tile.Construction.Travel.TrvControl.finalKey
        (Engine.finalState (.travel mode) w.bits)=some (.live key))
    (hchild : after.source=.travelRoute w p mode key live) : False := by
  obtain ⟨hf,hctx,hfr⟩ := final_target before after run dep ph bit first hk hsource htarget
  have hn := after.nonemptyWord
  rw [hctx] at hn
  change run.original.bits≠[] at hn
  have hL := List.length_pos_iff.mpr hn
  have hw := congrArg RunContext.word hctx
  rw [hchild] at hw
  change w=run.word.write run.original.bits at hw
  have hb : w.bits=run.original.bits := by rw [hw]; rfl
  have hp := hsuccessor.position
  change before.frame.place before.localMove.1=after.frame.place after.predecessorLocal at hp
  rw [final_localMove before run dep ph bit first hk hsource hlast,hf,hfr] at hp
  simp only [Occurrence.predecessorLocal,dif_pos hfirst,hchild,SourcePiece.producer] at hp
  rw [final_parent_point run ph hL,hb,column_point _ _ (by omega)] at hp
  have hcast : ((run.original.bits.length-1:Nat):Int)=
      (run.original.bits.length:Int)-1 := Nat.cast_sub (by omega)
  rw [hcast] at hp
  have hnum : 32*((run.original.bits.length:Int)-1)+31=
      32*(run.original.bits.length:Int)-1 := by ring
  rw [hnum] at hp
  have he := frame_contact_coordinate run ph run.original.bits.length hp
  have hm := Nat.mod_lt (17*ph) (by decide : 0<32)
  have hg : (0:Int)≤run.generation := Nat.cast_nonneg _
  simp only [Tile.Construction.Passes.Delay.StructuralRouteGeometry.depositOffset] at he
  omega

/-- Actual contact bounds the output count directly; no claim about
arbitrarily late stages or post-exhaustion rows is needed. -/
theorem contact_outsBefore (run : DelayRun) (ph : Nat) (bit first : Bool)
    (hk : run.key=.deposit ph bit first true) (c : Nat)
    (hc : c<run.original.bits.length)
    (he :
        17*(run.generation:Int)+Tile.Construction.Passes.Delay.StructuralRouteGeometry.depositOffset
        ph=
      32*((run.original.bits.length:Int)-(c:Int))-15) :
    Tile.Construction.Passes.Delay.Word.outsBefore run.generation=run.original.bits.length-c-1 := by
  obtain ⟨_,_,hph,hOut⟩ := final_key_data run ph bit first hk
  have hphase : outputPhase
      (⟨run.generation%32,Nat.mod_lt _ (by omega)⟩ : Fin 32)=true := by
    have hbound : run.generation%32<32 := Nat.mod_lt _ (by decide)
    dsimp only [Tile.Construction.Passes.Delay.Word.isOutPhase] at hOut
    rw [dif_pos hbound] at hOut
    exact hOut
  have hb := Tile.Construction.Passes.Delay.StageGeometry.depositOffset_bounds
    (⟨run.generation%32,Nat.mod_lt _ (by omega)⟩ : Fin 32) hphase
  have hr : (17*(run.generation%32))%32=(17*run.generation)%32 := by
    simp [Nat.mul_mod]
  simp only [Tile.Construction.Passes.Delay.StructuralRouteGeometry.depositOffset] at hb he
  rw [hph,hr] at he
  rw [hr] at hb
  have hrem : (17*run.generation)%32≤16 := by omega
  have hnat : 17*run.generation=
      32*(run.original.bits.length-c-1)+(17*run.generation)%32 := by omega
  unfold Tile.Construction.Passes.Delay.Word.outsBefore
  omega

/-- A true original header and the actual contact force column zero.
The positive-column branch supplies the length bound for stage_keys. -/
theorem station_true_header_column_zero (before after : Occurrence) (run : DelayRun)
    (dep : ∃ ph bit first final, run.key=.deposit ph bit first final)
    (ph : Nat) (bit first : Bool) (hk : run.key=.deposit ph bit first true)
    (hsource : before.source=.delayNew run dep)
    (hsuccessor : SourceSuccessor before after)
    (htarget : before.source.handoff before.frame=
      some (.outgoing after.source.context after.frame))
    (hlast : before.index.val+1=(before.source.moves before.frame.turn).length)
    (hfirst : after.index.val=0)
    (w : WordVersion) (p : Parity) (mode : Tile.Construction.Travel.TrvKey.Mode)
    (c : Fin w.bits.length) (hchild : after.source=.travelStation w p mode c)
    (hhead : run.original.bits.head?=some true) : c.val=0 := by
  have he := station_contact_coordinate before after run dep ph bit first hk hsource
    hsuccessor htarget hlast hfirst w p mode c hchild
  have hctx := (final_target before after run dep ph bit first hk hsource htarget).2.1
  have hw := congrArg RunContext.word hctx
  rw [hchild] at hw
  change w=run.word.write run.original.bits at hw
  have hbits : w.bits=run.original.bits := by rw [hw]; rfl
  have hc : c.val<run.original.bits.length := by rw [←hbits]; exact c.isLt
  by_contra hc0
  have hL : 2≤run.original.bits.length := by omega
  have hm := contact_outsBefore run ph bit first hk c.val hc he
  have hout := (final_key_data run ph bit first hk).2.2.2
  have hg := (Tile.Construction.Passes.Delay.Word.output_iff run.generation).2 hout
  have hstage := (Tile.Construction.Passes.Delay.Word.stage_keys run.original.bits hhead hL).1
    (Tile.Construction.Passes.Delay.Word.outsBefore run.generation) (by rw [hm]; omega)
  rw [hg] at hstage
  have hkey := hk.symm.trans ((Tile.Construction.Passes.Delay.Generation.run_key_eq run).trans
      hstage)
  have hfinal := (DKey.deposit.inj hkey).2.2.2
  have hlastout : Tile.Construction.Passes.Delay.Word.outsBefore run.generation=
      run.original.bits.length-1 := of_decide_eq_true hfinal.symm
  omega

/-- Only the two literal header rows are inspected. -/
theorem travel_header_false_sink (mode : Tile.Construction.Travel.TrvKey.Mode) :
    Tile.Construction.Travel.TrvControl.step (Tile.Construction.Travel.TrvControl.initial mode)
        false=badState := by
  cases mode <;> decide

/-- Only the two transitions of literal row 11 are inspected. -/
theorem travel_sink_absorbing (b : Bool) :
    Tile.Construction.Travel.TrvControl.step badState b=badState := by
  cases b <;> decide

theorem sink_prefix_run (mode : Tile.Construction.Travel.TrvKey.Mode) : ∀ xs : List Bool,
    (bitRun (Engine.delta (.travel mode)) badState xs).2=badState
  | [] => rfl
  | b::bs => by
    have hs := travel_sink_absorbing b
    simpa only [bitRun,Engine.delta,hs] using sink_prefix_run mode bs

/-- Every positive original prefix beginning false has actual state 11;
this is induction on the remaining input, not a controller census. -/
theorem false_header_prefix_sink (mode : Tile.Construction.Travel.TrvKey.Mode)
    (w : List Bool) (c : Nat) (hw : w.head?=some false) (hc : 0<c) :
    Engine.stateAt (.travel mode) w c=badState := by
  obtain ⟨rest,hr⟩ : ∃ rest,w.take c=false::rest := by
    cases w with
    | nil => simp at hw
    | cons b bs =>
      have hb : b=false := by simpa using hw
      subst b
      cases c with
      | zero => omega
      | succ c => exact ⟨bs.take c,rfl⟩
  simp only [Engine.stateAt,Tile.Construction.Passes.Out.OutgoingSource.controlAt,hr,bitRun,
      Engine.delta,Engine.initial]
  rw [travel_header_false_sink]
  exact sink_prefix_run mode rest

/-- These four closed mode/parity spellings use only literal state 11. -/
theorem sink_lo_ne_gate (mode : Mode) (p : Parity) :
    Tile.Construction.Travel.TrvSpelling.northPortSpell (.lo p badState 3)≠
      Tile.Construction.Family.F0DelayTagged.gateBase mode p := by
  cases mode <;> cases p <;> decide

/-- The complete source LO spelling after a false header cannot be the
original DELAY launch gate at any positive actual prefix. -/
theorem false_header_lo_ne_gate (mode : Tile.Construction.Travel.TrvKey.Mode) (dmode : Mode)
    (p : Parity) (w : List Bool) (c : Nat)
    (hw : w.head?=some false) (hc : 0<c) :
    Tile.Construction.Travel.TrvSpelling.northPortSpell
      (.lo p (Engine.stateAt (.travel mode) w c) 3)≠
        Tile.Construction.Family.F0DelayTagged.gateBase dmode p := by
  rw [false_header_prefix_sink mode w c hw hc]
  exact sink_lo_ne_gate dmode p

theorem entry_routeDirection_translate
    (v a b : Position 3) :
    Tile.Construction.Select.Select.routeDirection
        (Position.translate v a) (Position.translate v b) =
      Tile.Construction.Select.Select.routeDirection a b := by
  unfold Tile.Construction.Select.Select.routeDirection
  have hf :
      (fun d : Direction 3 =>
        decide (nbr (Position.translate v a) d =
          Position.translate v b)) =
      (fun d : Direction 3 => decide (nbr a d = b)) := by
    funext d
    rw [Tile.Checker.FiniteSingletonTrace.route_nbr_translate]
    simp only [(Position.translate_injective v).eq_iff]
  rw [hf]

/-- The actual LU lies at local (-1,1,1), its declared producer
    at (-1,1,0). This is a six-direction lookup, not a state census. -/
theorem entry_lu_raw_inFace (v : Position 3) :
    Tile.Construction.Select.Select.routeDirection
      (Position.translate v (pos (-1) 1 1))
      (Position.translate v (pos (-1) 1 0)) = zm := by
  rw [entry_routeDirection_translate]
  decide

/-- The original first physical move is obtained from the emitted list,
    without discarding any faces of its full tile. -/
theorem occurrence_placed_head_zero
    (r : Occurrence) (hzero : r.index.val = 0) :
    (Tile.Construction.Intake.DeliveryMoves.placed r.frame
      (r.source.moves r.frame.turn)).head? =
      some (r.position,r.tile) := by
  have hn : 0 < (r.source.moves r.frame.turn).length := by
    have hi := r.index.isLt
    omega
  have hraw :
      (r.source.moves r.frame.turn).head? =
        some r.localMove := by
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hn]
    simp only [Occurrence.localMove,hzero]
  unfold Tile.Construction.Intake.DeliveryMoves.placed
  rw [List.head?_map,hraw]
  rfl

/-- The exact source-selected TRAVEL station, at its actual first
    occurrence, exposes the complete physical LU tile and the genuine
    downward input direction. -/
theorem actual_travel_first_lu
    (after : Occurrence) (w : WordVersion)
    (p : Tile.Construction.Passes.Delay.Control.Parity)
    (mu : Tile.Construction.Travel.TrvKey.Mode) (c : Fin w.bits.length)
    (hchild : after.source = .travelStation w p mu c)
    (hfirst : after.index.val = 0) :
    after.tile =
        plainTile after.frame.turn
          (Tile.Construction.Travel.TrvReader.readerTile p
            (Engine.stateAt (.travel mu) w.bits c.val)
            (w.bits[c.val]'c.isLt) .lu) ∧
      after.inputFace = zm := by
  have hh := Tile.Construction.Arm.Parents.travelStation_head
    w p mu c after.frame
  have hocc := occurrence_placed_head_zero after hfirst
  rw [hchild] at hocc
  have hpair := Option.some.inj (hocc.symm.trans hh)
  have htile :
      after.tile =
        plainTile after.frame.turn
          (Tile.Construction.Travel.TrvReader.readerTile p
            (Engine.stateAt (.travel mu) w.bits c.val)
            (w.bits[c.val]'c.isLt) .lu) :=
    congrArg Prod.snd hpair
  have hlocal :
      after.localMove.1 =
        Position.translate (columnOrigin w.bits.length c.val)
          (pos (-1) 1 1) := by
    have hp := congrArg Prod.fst hpair
    change after.frame.place after.localMove.1 =
      after.frame.place
        (Position.translate (columnOrigin w.bits.length c.val)
          (pos (-1) 1 1)) at hp
    apply QuarterTurn.rotatePosition_injective (Tile.Construction.Native.QT.rhoPow
        after.frame.turn.val)
    exact add_left_cancel hp
  have hpred :
      after.predecessorLocal =
        Position.translate (columnOrigin w.bits.length c.val)
          (pos (-1) 1 0) := by
    simp only [Occurrence.predecessorLocal,dif_pos hfirst]
    rw [hchild]
    rfl
  refine ⟨htile,?_⟩
  unfold Occurrence.inputFace
  rw [hlocal,hpred,entry_lu_raw_inFace]
  change QuarterTurn.rotateDirection
    (Tile.Construction.Native.QT.rhoPow after.frame.turn.val) zm = zm
  generalize after.frame.turn = t
  fin_cases t <;> rfl

theorem actual_travel_first_lu_face
    (after : Occurrence) (w : WordVersion)
    (p : Tile.Construction.Passes.Delay.Control.Parity)
    (mu : Tile.Construction.Travel.TrvKey.Mode) (c : Fin w.bits.length)
    (hchild : after.source = .travelStation w p mu c)
    (hfirst : after.index.val = 0) :
    after.tile zm =
      some (Tile.Construction.Frames.Frozen.label after.frame.turn
        (Tile.Construction.Travel.TrvSpelling.northPortSpell
          (.lo p (Engine.stateAt (.travel mu) w.bits c.val) 3))) := by
  have ht := (actual_travel_first_lu after w p mu c hchild hfirst).1
  rw [ht,Tile.Construction.Passes.Out.OutgoingSource.plainTile_eq,
      Tile.Construction.Frames.Frozen.tile_apply]
  have hz :
      ((Tile.Construction.Family.FrameAction.dirPerm
        (Tile.Construction.Native.QT.rhoPow after.frame.turn.val)).symm zm) = zm := by
    generalize after.frame.turn = t
    fin_cases t <;> rfl
  rw [hz]
  simp [Tile.Construction.Travel.TrvReader.readerTile]

/-- the source analysis: the original full parent F1-tagged gate and the original
    first TRAVEL station .lu receiver have the same BASE LO String.
    No extra assumptions, no source replacement, no global theorem. -/
theorem final_station_lo_contact
    (before after : Occurrence) (run : DelayRun)
    (dep : ∃ ph bit first final,
      run.key = Tile.Construction.Passes.Delay.Control.DKey.deposit ph bit first final)
    (ph : Nat) (bit first : Bool)
    (hk : run.key = .deposit ph bit first true)
    (hsource : before.source = .delayNew run dep)
    (hsuccessor : SourceSuccessor before after)
    (htarget : before.source.handoff before.frame =
      some (.outgoing after.source.context after.frame))
    (hlast : before.index.val+1 =
      (before.source.moves before.frame.turn).length)
    (hfirst : after.index.val = 0)
    (w : WordVersion) (p : Tile.Construction.Passes.Delay.Control.Parity)
    (mu : Tile.Construction.Travel.TrvKey.Mode) (c : Fin w.bits.length)
    (hchild : after.source = .travelStation w p mu c) :
    Tile.Construction.Travel.TrvSpelling.northPortSpell
      (.lo p (Engine.stateAt (.travel mu) w.bits c.val) 3) =
      Tile.Construction.Family.F0DelayTagged.gateBase run.mode p := by
  let a := depositParams run dep

  /- 1. Checked control and target APIs: no repeated phase derivation. -/
  have hfields := final_key_data run ph bit first hk
  have hkey : Tile.Construction.Passes.Delay.DepositRepairStock.key a =
      .deposit ph true false true := by
    change run.key = .deposit ph true false true
    simpa only [hfields.1,hfields.2.1] using hk
  obtain ⟨hbefore,hcontext,hafter⟩ :=
    final_target before after run dep ph bit first hk hsource htarget
  have hparity : p = uniformLaunch run.parity ph := by
    have hctx := congrArg RunContext.kind hcontext
    rw [hchild] at hctx
    change RunKind.travel p mu =
      RunKind.travel (uniformLaunch run.parity ph)
        (Tile.Construction.Passes.Delay.DepositTravelBoundary.travelMode run.mode) at hctx
    injection hctx with hpar _
  have hturn : after.frame.turn =
      (1 : Fin 4) + before.frame.turn := by
    calc
      after.frame.turn = run.turnedFrame.turn :=
        congrArg NativeFrame.turn hafter
      _ = (1 : Fin 4) + run.frame.turn := rfl
      _ = (1 : Fin 4) + before.frame.turn :=
        congrArg (fun j : Fin 4 => (1 : Fin 4) + j)
          (congrArg NativeFrame.turn hbefore).symm

  /- 2. The CHECKED exact last source move supplies the complete F1
     newTile; its physical +z face is evaluated by the ORIGINAL serial
     output rule, including the intrinsic gate-tag ONE. -/
  have hlastMove :=
    final_localMove before run dep ph bit first hk hsource hlast
  have hparentTile : before.tile =
      Tile.Construction.Passes.Delay.DepositRepairStock.newTile a before.frame.turn
        (Tile.Construction.Passes.Delay.DepositRepairContacts.lastIndex a) := by
    change before.localMove.2 = _
    exact congrArg Prod.snd hlastMove
  have hprefix :
      Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixFinal run.mode run.parity
        (Tile.Construction.Passes.Delay.DepositRepairStock.key a) =
      some (zp,.gate run.mode (uniformLaunch run.parity ph)) := by
    rw [hkey]
    rfl
  have hrawGate :=
    Tile.Construction.Passes.Delay.DepositRepairContacts.newTile_last_output
      a before.frame.turn zp
      (.gate run.mode (uniformLaunch run.parity ph))
      hprefix (Tile.Construction.Passes.Delay.DepositRepairContacts.final_last_geometry a ph hkey).2
  rw [Tile.Construction.Passes.Delay.DepositRepairContacts.frame_zp,
    Tile.Construction.Passes.Delay.DepositRepairLabels.boundary_gate] at hrawGate
  have hparentFace :
      before.tile zp =
        some (Tile.Construction.Family.F0DelayTagged.render
          (Tile.Construction.Family.F0DelayTagged.gateBase run.mode p,
            after.frame.turn)) := by
    rw [hparentTile]
    simpa only [hparity,hturn] using hrawGate

  /- 3. The actual index-0 child direction and the original *complete*
     reader tile. No abstract receiver, handwaved inputFace, or substitution
     of renderedLU for the actual station head. -/
  obtain ⟨hchildTile,hinput⟩ :=
    actual_travel_first_lu after w p mu c hchild hfirst
  have hchildFace :=
    actual_travel_first_lu_face after w p mu c hchild hfirst
  obtain ⟨g,hrecv,hsend⟩ := hsuccessor.port
  rw [hinput] at hrecv hsend
  have hsend' : before.tile zp = some g := by
    simpa only [show zm.opposite = zp by decide] using hsend
  have hframed :
      Tile.Construction.Frames.Frozen.label after.frame.turn
          (Tile.Construction.Travel.TrvSpelling.northPortSpell
            (.lo p (Engine.stateAt (.travel mu) w.bits c.val) 3)) =
        Tile.Construction.Family.F0DelayTagged.render
          (Tile.Construction.Family.F0DelayTagged.gateBase run.mode p,after.frame.turn) := by
    apply Option.some.inj
    calc
      some (Tile.Construction.Frames.Frozen.label after.frame.turn
        (Tile.Construction.Travel.TrvSpelling.northPortSpell
          (.lo p (Engine.stateAt (.travel mu) w.bits c.val) 3))) =
          after.tile zm := hchildFace.symm
      _ = some g := hrecv
      _ = before.tile zp := hsend'.symm
      _ = some (Tile.Construction.Family.F0DelayTagged.render
        (Tile.Construction.Family.F0DelayTagged.gateBase run.mode p,after.frame.turn)) :=
          hparentFace

  /- 4. Both faces are rendered in exactly after.frame.turn. Only
     NOW cancel the common rendering. No F1/plainTile identification. -/
  apply Tile.Construction.Frames.Frozen.label_injective after.frame.turn
  calc
    Tile.Construction.Frames.Frozen.label after.frame.turn
        (Tile.Construction.Travel.TrvSpelling.northPortSpell
          (.lo p (Engine.stateAt (.travel mu) w.bits c.val) 3)) =
      Tile.Construction.Family.F0DelayTagged.render
        (Tile.Construction.Family.F0DelayTagged.gateBase run.mode p,after.frame.turn) :=
          hframed
    _ = Tile.Construction.Frames.Frozen.label after.frame.turn
        (Tile.Construction.Family.F0DelayTagged.gateBase run.mode p) := by
      rw [Tile.Construction.Passes.Delay.DepositProbeTailBoundary.render_eq_frame,
        ← Tile.Construction.Passes.Delay.DepositProbeTailBoundary.frozen_eq_frame]

theorem false_head_of_ne_true (w : List Bool) (hne : w≠[])
    (ht : w.head?≠some true) : w.head?=some false := by
  cases w with
  | nil => exact False.elim (hne rfl)
  | cons b rest => cases b <;> simp_all

/-- The remaining original DELAY-new handoff arm, for every source word
and generation. The first-bit split is internal to the proof. -/
theorem delay_new_handoff_entry
    {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length=1}
    (before after : Occurrence) (run : DelayRun)
    (dep : ∃ ph bit first final, run.key=.deposit ph bit first final)
    (hsource : before.source=.delayNew run dep)
    (hsuccessor : SourceSuccessor before after)
    (htarget : before.source.handoff before.frame=
      some (.outgoing after.source.context after.frame))
    (hlast : before.index.val+1=(before.source.moves before.frame.turn).length)
    (hfirst : after.index.val=0) :
    Tile.Construction.Passes.Cbp.Adm0.SourceMaterial.IsEntry (code := code) (hcode := hcode)
        (hseed := hseed)
      (.outgoing after) := by
  obtain ⟨ph,bit,first,hk⟩ := target_final_key before after run dep hsource htarget
  have hctx := (final_target before after run dep ph bit first hk hsource htarget).2.1
  cases hchild : after.source
  case travelStation w p mode c =>
    have hz : c.val=0 := by
      by_cases hhead : run.original.bits.head?=some true
      · exact station_true_header_column_zero before after run dep ph bit first hk hsource
          hsuccessor htarget hlast hfirst w p mode c hchild hhead
      · by_contra hc0
        have hn := after.nonemptyWord
        rw [hctx] at hn
        change run.original.bits≠[] at hn
        have hh := false_head_of_ne_true run.original.bits hn hhead
        have hw := congrArg RunContext.word hctx
        rw [hchild] at hw
        change w=run.word.write run.original.bits at hw
        have hbits : w.bits=run.original.bits := by rw [hw]; rfl
        have hhead' : w.bits.head?=some false := by rw [hbits]; exact hh
        have hne := false_header_lo_ne_gate mode run.mode p w.bits c.val hhead' (by omega)
        exact hne (final_station_lo_contact before after run dep ph bit first hk hsource
          hsuccessor htarget hlast hfirst w p mode c hchild)
    simpa only [Tile.Construction.Passes.Cbp.Adm0.SourceMaterial.IsEntry,hchild] using And.intro hz
        hfirst
  case travelRoute w p mode key live =>
    exact (route_contact_false before after run dep ph bit first hk hsource hsuccessor
      htarget hlast hfirst w p mode key live hchild).elim
  all_goals
    have hkind := congrArg RunContext.kind hctx
    simp only [hchild,SourcePiece.context] at hkind
    cases hkind

/-- Every outgoing source handoff enters its actual run context. This
consumes all previously checked arms and the final-DELAY proof above. -/
theorem handoffEntry (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length=1) : Tile.Construction.Passes.Cbp.MaterialStep.HandoffEntry code hcode
        hseed := by
  intro before after hsuccessor htarget hlast hfirst
  cases hsource : before.source
  case bterm w side odd ex =>
    exact Tile.Construction.Intake.HandoffEntryGeometry.bterm_handoff_entry before after hsource
        htarget hfirst
  case lift1 w p key live =>
    exact Tile.Construction.Intake.HandoffEntryGeometry.lift_handoff_entry before after hsource
        htarget hfirst
  case copy w p pass mode =>
    by_cases hp : pass.val=0
    · exact Tile.Construction.Intake.HandoffEntryGeometry.copy_zero_handoff_entry before after
        hsource hp htarget hfirst
    · exact Tile.Construction.Intake.HandoffEntryGeometry.copy_one_handoff_entry before after
        hsource hp
        hsuccessor htarget hlast hfirst
  case travelRoute w p mode key live =>
    exact Tile.Construction.Intake.HandoffEntryGeometry.travel_handoff_entry before after hsource
      hsuccessor htarget hlast hfirst
  case delayIdle run ph key =>
    exact Tile.Construction.Intake.HandoffEntryGeometry.delay_idle_handoff_entry before after
        hsource
      hsuccessor htarget hlast hfirst
  case delayNew run dep =>
    exact delay_new_handoff_entry before after run dep hsource hsuccessor htarget hlast hfirst
  case delayTail run dep hc =>
    exact Tile.Construction.Intake.HandoffEntryGeometry.delay_tail_handoff_entry before after
        hsource
      hsuccessor htarget hlast hfirst
  case tdmRoute w pass mode p =>
    exact Tile.Construction.Intake.HandoffEntryGeometry.tdm_handoff_entry before after hsource
      hsuccessor htarget hlast hfirst
  case tdnRoute w pass p =>
    exact Tile.Construction.Intake.HandoffEntryGeometry.tdn_handoff_entry before after hsource
      hsuccessor htarget hlast hfirst
  all_goals simp [hsource,SourcePiece.handoff] at htarget

end

end Tile.Construction.Passes.Delay.HandoffEntry



end

-- source: Tile.Construction.Passes.Out.OutgoingPassWriters
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Out.OutgoingPassWriters

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

open Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Tower.BlockedOccupied

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

open Tile.Construction.Passes.Cbp.MaterialStep

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}
  {finish : (Tile.Construction.Tower.History.simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

theorem not_pending {before after : Occurrence} (h : NotOutStation after.source) :
    ¬ PendingRefinement before after := by
  intro pending
  cases ha : after.source <;> cases hb : before.source <;>
    simp [ha, NotOutStation] at h <;> simp [PendingRefinement, ha, hb] at pending

theorem not_fan_join {before : Dispatch.Occurrence} {after : Occurrence}
    (h : NotOutStation after.source) : ¬ Dispatch.OutgoingJoin before after := by
  intro joined
  cases ha : after.source <;> cases hb : before.source <;>
    simp [ha, NotOutStation] at h <;> simp [Dispatch.OutgoingJoin, ha, hb] at joined

/-- **Same-piece ancestry.** Every earlier source index of the piece of an actual registered
non-OUT-station occurrence is an actual earlier-or-equal registration of the same piece and
frame. -/
theorem piece_index_writer {raw : RawSkeleton history} {N : Nat} (T : Tower raw N) :
    ∀ (n : Nat) (p : history.NonseedOccurrence) (hp : history.rank p < N),
      history.rank p = n →
      ∀ (r : Occurrence), (T.1 p hp).source = .outgoing r → NotOutStation r.source →
      ∀ (k : Nat), k ≤ r.index.val →
        ∃ (a : history.NonseedOccurrence) (ha : history.rank a ≤ history.rank p)
          (w : Occurrence),
          (T.1 a (lt_of_le_of_lt ha hp)).source = .outgoing w ∧
          w.source = r.source ∧ w.frame = r.frame ∧ w.index.val = k := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro p hp hn r registered hnot k hk
    by_cases same : k = r.index.val
    · exact ⟨p, le_rfl, r, registered, rfl, rfl, same.symm⟩
    have positive : 0 < r.index.val := by omega
    obtain ⟨_, ⟨_, hseedC, hbirthC⟩, _, _⟩ := T.2 p hp
    cases href : (raw.parent p).atom.ref with
    | seed a =>
      have initial := hseedC a href
      rw [registered] at initial
      exact (initial : False).elim
    | birth m =>
      obtain ⟨parent, earlier, _, edge⟩ := hbirthC m href
      rw [registered] at edge
      generalize hparent : (restrict T.1 p hp parent earlier).source = source at edge
      cases edge with
      | dispatchOutgoing previous _ successor =>
        exact (not_fan_join hnot successor.graph).elim
      | outgoing previous _ successor =>
        rcases successor.graph with ⟨hs, hf, hi, -⟩ | ⟨-, -, refine, -⟩ |
            ⟨-, -, -, first, -⟩ | ⟨-, -, first, -⟩
        · obtain ⟨a, ha, w, hw, ws, wf, wi⟩ :=
            ih (history.rank parent) (hn ▸ earlier) parent (lt_trans earlier hp) rfl
              previous hparent (hs ▸ hnot) k (by omega)
          exact ⟨a, le_trans ha (le_of_lt earlier), w, hw, ws.trans hs, wf.trans hf, wi⟩
        · exact (not_pending hnot refine).elim
        · omega
        · omega

/-- **Join ancestry.** An actual registered index-zero non-entry occurrence of a
non-OUT-station piece was entered by a source join from an actual earlier completed piece in the
same frame. -/
theorem join_writer {raw : RawSkeleton history} {N : Nat} (T : Tower raw N)
    (p : history.NonseedOccurrence) (hp : history.rank p < N)
    (r : Occurrence) (registered : (T.1 p hp).source = .outgoing r)
    (hnot : NotOutStation r.source) (zero : r.index.val = 0)
    (notEntry : ¬ IsEntry (code := code) (hcode := hcode) (hseed := hseed) (.outgoing r)) :
    ∃ (a : history.NonseedOccurrence) (ha : history.rank a < history.rank p)
      (b : Occurrence),
      (T.1 a (lt_trans ha hp)).source = .outgoing b ∧
      PieceJoin b.source r.source ∧ b.frame = r.frame ∧
      b.index.val + 1 = (b.source.moves b.frame.turn).length := by
  obtain ⟨_, ⟨_, hseedC, hbirthC⟩, _, _⟩ := T.2 p hp
  cases href : (raw.parent p).atom.ref with
  | seed a =>
    have initial := hseedC a href
    rw [registered] at initial
    exact (initial : False).elim
  | birth m =>
    obtain ⟨parent, earlier, _, edge⟩ := hbirthC m href
    rw [registered] at edge
    generalize hparent : (restrict T.1 p hp parent earlier).source = source at edge
    cases edge with
    | dispatchOutgoing previous _ successor =>
      exact (not_fan_join hnot successor.graph).elim
    | outgoing previous _ successor =>
      rcases successor.graph with ⟨-, -, hi, -⟩ | ⟨-, hi, -, -⟩ |
          ⟨join, frame, last, -, -⟩ | ⟨target, last, first, -⟩
      · omega
      · omega
      · exact ⟨parent, earlier, previous, hparent, join, frame, last⟩
      · exact (notEntry (Tile.Construction.Passes.Delay.HandoffEntry.handoffEntry code hcode hseed
          previous r successor target last first)).elim

/-- The framed position of a registered writer is its literal indexed source move. -/
theorem writer_position (w : Occurrence) (piece : SourcePiece) (frame : NativeFrame)
    (index : Fin (piece.moves frame.turn).length)
    (hs : w.source = piece) (hf : w.frame = frame) (hi : w.index.val = index.val) :
    w.position = frame.place ((piece.moves frame.turn).get index).1 := by
  unfold Occurrence.position Occurrence.localMove
  subst hs hf
  simp only [hi, List.get_eq_getElem]

/-- Completed piece: every source index of the piece of a registered last-index
non-OUT-station occurrence is registered, with its framed position. -/
theorem completed_piece_writer {raw : RawSkeleton history} {N : Nat} (T : Tower raw N)
    (p : history.NonseedOccurrence) (hp : history.rank p < N)
    (r : Occurrence) (registered : (T.1 p hp).source = .outgoing r)
    (hnot : NotOutStation r.source)
    (last : r.index.val + 1 = (r.source.moves r.frame.turn).length)
    (index : Fin (r.source.moves r.frame.turn).length) :
    ∃ (a : history.NonseedOccurrence) (ha : history.rank a ≤ history.rank p)
      (w : Occurrence),
      (T.1 a (lt_of_le_of_lt ha hp)).source = .outgoing w ∧
      w.source = r.source ∧ w.frame = r.frame ∧
      w.position = r.frame.place ((r.source.moves r.frame.turn).get index).1 := by
  obtain ⟨a, ha, w, hw, ws, wf, wi⟩ :=
    piece_index_writer T _ p hp rfl r registered hnot index.val (by have := index.isLt; omega)
  exact ⟨a, ha, w, hw, ws, wf, writer_position w r.source r.frame index ws wf wi⟩

end Tile.Construction.Passes.Out.OutgoingPassWriters



end

-- source: Tile.Construction.Passes.Delay.Lineage
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.Lineage

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Checker.TreeStock (pos)

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

open Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

open Tile.Construction.Passes.Cbp.MaterialStep

open Tile.Construction.Passes.Delay.Generation

theorem ready_of_kind {ctx : RunContext}
    (hd : ∀ run : DelayRun, ctx.kind ≠ .delay run)
    (ht : ∀ (pass : Fin 3) (mode p : Bool), ctx.kind ≠ .tdm pass mode p) : DelayReady ctx :=
  ⟨delayBounded_of_not_delay hd, fun run hk => absurd hk (hd run),
    fun pass mode p hk => absurd hk (ht pass mode p)⟩

theorem header_not_live (mode : Tile.Construction.Travel.TrvKey.Mode)
    (key : Tile.Construction.Travel.TrvKey.Key) :
    Tile.Construction.Travel.TrvControl.finalKey (Tile.Construction.Travel.TrvControl.initial
        mode) ≠ some (.live key) := by
  cases mode <;> cases key <;> decide

theorem sink_not_live (key : Tile.Construction.Travel.TrvKey.Key) :
    Tile.Construction.Travel.TrvControl.finalKey sinkState ≠ some (.live key) := by
  cases key <;> decide

theorem one_not_live (mode : Tile.Construction.Travel.TrvKey.Mode)
    (key : Tile.Construction.Travel.TrvKey.Key) :
    Tile.Construction.Travel.TrvControl.finalKey
      (Tile.Construction.Travel.TrvControl.step (Tile.Construction.Travel.TrvControl.initial mode)
          true) ≠ some (.live key) := by
  cases mode <;> cases key <;> decide

/-- **A live TRAVEL route reads a stoppable word.** -/
theorem live_stoppable (mode : Tile.Construction.Travel.TrvKey.Mode) (w : List Bool)
    (key : Tile.Construction.Travel.TrvKey.Key)
    (live : Tile.Construction.Travel.TrvControl.finalKey (Engine.finalState (.travel mode) w) =
        some (.live key)) :
    Stoppable w := by
  match w with
  | [] => exact (header_not_live mode key live).elim
  | false :: rest =>
    have hs := Tile.Construction.Passes.Delay.HandoffEntry.false_header_prefix_sink mode
        (false :: rest)
      (false :: rest).length rfl (by simp)
    have e : Engine.finalState (.travel mode) (false :: rest) =
        Engine.stateAt (.travel mode) (false :: rest) (false :: rest).length := by
      simp only
          [Engine.finalState, Engine.stateAt, Tile.Construction.Passes.Out.OutgoingSource.controlAt,
          List.take_length]
    rw [e, hs] at live
    exact (sink_not_live key live).elim
  | [true] => exact (one_not_live mode key live).elim
  | true :: b :: rest => exact ⟨rfl, by simp⟩

/-- Every handoff target of a ready source is ready. -/
theorem ready_handoff {piece : SourcePiece} {frame frame' : NativeFrame} {ctx : RunContext}
    (hpiece : DelayReady piece.context)
    (h : piece.handoff frame = some (.outgoing ctx frame')) : DelayReady ctx := by
  refine ⟨delayBounded_handoff hpiece.1 h, ?_⟩
  cases piece with
  | bterm word side odd exit =>
      simp only [SourcePiece.handoff, Option.some.injEq, HandoffTarget.outgoing.injEq] at h
      obtain ⟨rfl, -⟩ := h
      exact ⟨fun run hk => (by cases hk), fun _ _ _ hk => (by cases hk)⟩
  | lift1 word p key live =>
      simp only [SourcePiece.handoff, Option.some.injEq, HandoffTarget.outgoing.injEq] at h
      obtain ⟨rfl, -⟩ := h
      exact ⟨fun run hk => (by cases hk), fun _ _ _ hk => (by cases hk)⟩
  | copy word p pass mode =>
      simp only [SourcePiece.handoff] at h
      split_ifs at h <;>
      · simp only [Option.some.injEq, HandoffTarget.outgoing.injEq] at h
        obtain ⟨rfl, -⟩ := h
        exact ⟨fun run hk => (by cases hk), fun _ _ _ hk => (by cases hk)⟩
  | travelRoute word p mode key live =>
      have hw := stoppable_travel_output mode (live_stoppable mode word.bits key live)
      simp only [SourcePiece.handoff, travelReceiver, Option.some.injEq] at h
      split at h
      · simp only [HandoffTarget.outgoing.injEq] at h
        obtain ⟨rfl, -⟩ := h
        exact ⟨fun run hk => (by cases hk), fun _ _ _ hk => (by cases hk)⟩
      · simp only [HandoffTarget.outgoing.injEq] at h
        obtain ⟨rfl, -⟩ := h
        refine ⟨fun run hk => ?_, fun _ _ _ hk => by cases hk⟩
        cases hk
        exact hw
      · simp only [HandoffTarget.outgoing.injEq] at h
        obtain ⟨rfl, -⟩ := h
        exact ⟨fun run hk => (by cases hk), fun _ _ _ _ => hw⟩
      · simp only [HandoffTarget.outgoing.injEq] at h
        obtain ⟨rfl, -⟩ := h
        exact ⟨fun run hk => (by cases hk), fun _ _ _ hk => (by cases hk)⟩
  | delayIdle run phase key =>
      simp only [SourcePiece.handoff, Option.some.injEq, HandoffTarget.outgoing.injEq] at h
      obtain ⟨rfl, -⟩ := h
      refine ⟨fun run' hk => ?_, fun _ _ _ hk => by cases hk⟩
      cases hk
      exact hpiece.2.1 run rfl
  | delayTail run deposit continuing =>
      simp only [SourcePiece.handoff, Option.some.injEq, HandoffTarget.outgoing.injEq] at h
      obtain ⟨rfl, -⟩ := h
      refine ⟨fun run' hk => ?_, fun _ _ _ hk => by cases hk⟩
      cases hk
      exact hpiece.2.1 run rfl
  | delayNew run deposit =>
      simp only [SourcePiece.handoff] at h
      split at h
      · simp only [Option.some.injEq, HandoffTarget.outgoing.injEq] at h
        obtain ⟨rfl, -⟩ := h
        exact ⟨fun run hk => (by cases hk), fun _ _ _ hk => (by cases hk)⟩
      · cases h
  | tdmRoute word pass mode p =>
      have hw : Stoppable word.bits := hpiece.2.2 pass mode p rfl
      have hout : (word.write (SourcePiece.tdmRoute word pass mode p).output).bits = word.bits := by
        simp only [WordVersion.write, SourcePiece.output, tdm_output]
      simp only [SourcePiece.handoff] at h
      split_ifs at h
      · simp only [Option.some.injEq, HandoffTarget.outgoing.injEq] at h
        obtain ⟨rfl, -⟩ := h
        refine ⟨fun run hk => (by cases hk), fun _ _ _ _ => ?_⟩
        rw [hout]; exact hw
      · simp only [Option.some.injEq, HandoffTarget.outgoing.injEq] at h
        obtain ⟨rfl, -⟩ := h
        refine ⟨fun run hk => ?_, fun _ _ _ hk => by cases hk⟩
        cases hk
        rw [hout]; exact hw
  | tdnRoute word pass p =>
      simp only [SourcePiece.handoff] at h
      split_ifs at h
      · simp only [Option.some.injEq, HandoffTarget.outgoing.injEq] at h
        obtain ⟨rfl, -⟩ := h
        exact ⟨fun run hk => (by cases hk), fun _ _ _ hk => (by cases hk)⟩
      · cases h
  | outStation | outExtra | travelStation | delayStation | tdmStation | tdnStation =>
      simp [SourcePiece.handoff] at h

/-- **Closure**: every outgoing source edge keeps `DelayReady`. -/
theorem ready_step {parent child : Occurrence} (edge : SourceSuccessor parent child)
    (h : DelayReady parent.source.context) : DelayReady child.source.context := by
  cases edge.graph with
  | serial source _ _ _ => rw [← source]; exact h
  | pending _ _ refine _ =>
      unfold PendingRefinement at refine
      split at refine
      · rename_i hc
        apply ready_of_kind
        · intro run hk; rw [hc] at hk; simp [SourcePiece.context] at hk
        · intro pass mode p hk; rw [hc] at hk; simp [SourcePiece.context] at hk
      · exact refine.elim
  | join join _ _ _ _ => rw [← join.context_eq]; exact h
  | handoff target _ _ _ => exact ready_handoff h target

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

/-- **Actual DELAY readiness.** -/
theorem delay_ready {raw : RawSkeleton history} {N : Nat} (T : Tower raw N) :
    ∀ (n : Nat) (p : history.NonseedOccurrence) (hp : history.rank p < N),
      history.rank p = n →
      ∀ (r : Occurrence), (T.1 p hp).source = .outgoing r → DelayReady r.source.context := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro p hp hn r registered
    obtain ⟨_, ⟨_, hseedC, hbirthC⟩, _, _⟩ := T.2 p hp
    cases href : (raw.parent p).atom.ref with
    | seed a =>
      have initial := hseedC a href
      rw [registered] at initial
      exact (initial : False).elim
    | birth b =>
      obtain ⟨parent, earlier, _, edge⟩ := hbirthC b href
      rw [registered] at edge
      generalize hparent : (restrict T.1 p hp parent earlier).source = source at edge
      cases edge with
      | dispatchOutgoing previous _ successor =>
        obtain ⟨_, _, _, _, _, kind, _⟩ :=
          Tile.Construction.Passes.Fan.OutgoingExitCapCover.fan_outgoing_join_data successor
        apply ready_of_kind
        · intro run hk; rw [kind] at hk; cases hk
        · intro pass mode p hk; rw [kind] at hk; cases hk
      | outgoing previous _ successor =>
        exact ready_step successor
          (ih (history.rank parent) (hn ▸ earlier) parent (lt_trans earlier hp) rfl
            previous hparent)

/-- Actual DELAY runs are stoppable and bounded. -/
theorem delay_run_ready {raw : RawSkeleton history} {N : Nat} (T : Tower raw N)
    (p : history.NonseedOccurrence) (hp : history.rank p < N)
    (r : Occurrence) (registered : (T.1 p hp).source = .outgoing r)
    (run : DelayRun) (hk : r.source.context.kind = .delay run) :
    Stoppable run.original.bits ∧ run.generation ≤ lastGeneration run.original.bits := by
  have h := delay_ready T _ p hp rfl r registered
  have hw := h.2.1 run hk
  exact ⟨hw, h.1 run hk hw⟩

end Tile.Construction.Passes.Delay.Lineage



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

open Tile.Construction.Passes.Out.BtermLiftJ (sh tailC segC headCell headPiece segsC)

open Tile.Construction.Family.SelectKeyedRoute (Phase)

open Tile.Construction.Chain.LiftOutBox (sx)

end Tile.Construction.Travel.AdjacentConsistent



end

-- source: Tile.Construction.Passes.Out.OutgoingStripCover
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Out.OutgoingStripCover

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Checker.TreeStock (pos)

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

open Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

open Tile.Construction.Passes.Cbp.MaterialStep

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}

/-- The literal shape of a strip need. -/
theorem strip_cases (word : WordVersion) (frame : NativeFrame) {need : Need}
    (member : need ∈ strip word frame) :
    (∃ column : Fin word.bits.length,
      need = ⟨.read column.val (word.bits.get column),
        frame.place (Position.translate (columnOrigin word.bits.length column.val)
          (Tile.Construction.Passes.Delay.Driver.readGuard (word.bits.get column)))⟩ ∨
      need = ⟨.exit column.val (decide (column.val+1 = word.bits.length)),
        frame.place (Position.translate (columnOrigin word.bits.length column.val)
          (Tile.Construction.Passes.Delay.Driver.exitGuard (decide
              (column.val+1 = word.bits.length))))⟩) ∨
    need = ⟨.cap, frame.place (Position.translate
      (columnOrigin word.bits.length (word.bits.length-1)) (pos 31 1 1))⟩ ∨
    need = ⟨.stop, frame.place (pos (-1) 8 4)⟩ ∨
    need = ⟨.parent, frame.place (pos (-1) 1 0)⟩ := by
  unfold strip at member
  rcases List.mem_append.mp member with member | member
  · obtain ⟨column, _, atColumn⟩ := List.mem_flatMap.mp member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at atColumn
    exact Or.inl ⟨column, atColumn⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))

variable {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

/-- **Ordinary recipe.** An actual earlier registration of the gate's run context and frame at
the need's site, with the actual completed gate as auxiliary. -/
theorem ordinary_cover {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) (c : history.NonseedOccurrence) (hc : history.rank c = N)
    (p : history.NonseedOccurrence) (hp : history.rank p < history.rank c)
    (gate : Occurrence) (registered : (prevOf T c hc p hp).source = .outgoing gate)
    (context : RunContext) (frame : NativeFrame)
    (target : gate.source.handoff gate.frame = some (.outgoing context frame))
    (last : gate.index.val + 1 = (gate.source.moves gate.frame.turn).length)
    (a : history.NonseedOccurrence) (ha : history.rank a < history.rank c) (writer : Occurrence)
    (hw : (prevOf T c hc a ha).source = .outgoing writer)
    (sameContext : writer.source.context = gate.source.context)
        (sameFrame : writer.frame = gate.frame)
    (need : Need) (site : writer.position = need.position) :
    Nonempty (SourceCover (prevOf T c hc) (.outgoing context frame) need) := by
  refine ⟨{
    recipe := .outgoing context frame need gate writer target last sameContext sameFrame site
    writer := ?_
    auxiliary := ?_ }⟩
  · intro source equal
    have same : (AuthSource.outgoing writer : AuthSource code hcode hseed) = source :=
      Option.some.inj equal
    exact ⟨a, ha, hw.trans same⟩
  · intro source member
    simp only [Recipe.auxiliary, List.mem_singleton] at member
    subst source
    exact ⟨p, hp, registered⟩

/-- **Ordinary entry cover.** -/
theorem ordinary_entry_cover {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) (c : history.NonseedOccurrence) (hc : history.rank c = N)
    (reg : AuthRegistration history c) (hedge : EdgeData (raw := raw) (prevOf T c hc) reg)
    (after : Occurrence) (hreg : reg.source = .outgoing after) (entry : IsEntry reg.source)
    (p : history.NonseedOccurrence) (hp : history.rank p < history.rank c)
    (gate : Occurrence) (registered : (prevOf T c hc p hp).source = .outgoing gate)
    (target : gate.source.handoff gate.frame = some (.outgoing after.source.context after.frame))
    (last : gate.index.val + 1 = (gate.source.moves gate.frame.turn).length)
    (writers : StripWriters T p (hc ▸ hp) gate after.source.context after.frame)
    (i : Fin (needs hcode hseed (.outgoing after.source.context after.frame)).length) :
    Nonempty (SourceCover (prevOf T c hc) (.outgoing after.source.context after.frame)
      ((needs hcode hseed (.outgoing after.source.context after.frame)).get i)) := by
  by_cases parent : ((needs hcode hseed (.outgoing after.source.context after.frame)).get i).kind =
      .parent
  · exact Tile.Construction.Passes.Out.OutgoingParentCover.outgoing_parent_branch (prevOf T c hc)
      reg hedge after hreg
      entry i parent
  · have member : (needs hcode hseed (.outgoing after.source.context after.frame)).get i ∈
        strip after.source.context.word after.frame := by
      have h := List.get_mem (needs hcode hseed (.outgoing after.source.context after.frame)) i
      simpa only [needs] using h
    obtain ⟨a, ha, writer, hw, sameContext, sameFrame, site⟩ := writers _ member parent
    exact ordinary_cover T c hc p hp gate registered _ _ target last a (lt_of_le_of_lt ha hp) writer
      hw sameContext sameFrame _ site

end Tile.Construction.Passes.Out.OutgoingStripCover



end

-- source: Tile.Construction.Passes.Tdn.StripWriters
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdn.StripWriters

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Checker.TreeStock (pos)

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

open Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

open Tile.Construction.Passes.Cbp.MaterialStep

open Tile.Construction.Passes.Out.OutgoingPassWriters

open Tile.Construction.Passes.Out.OutgoingStationChain

open Tile.Construction.Passes.Out.OutgoingStripCover

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}

/-- The TDN handoff below pass 11 keeps the word bits and shifts by `(0,17,-7)`. -/
theorem tdn_target (gate : Occurrence) (word : WordVersion) (pass : Fin 12) (parity : Bool)
    (piece : gate.source = .tdnRoute word pass parity)
    (context : RunContext) (frame : NativeFrame)
    (target : gate.source.handoff gate.frame = some (.outgoing context frame)) :
    context.word.bits = word.bits ∧ frame = gate.frame.shift (pos 0 17 (-7)) := by
  rw [piece] at target
  simp only [SourcePiece.handoff] at target
  split at target
  · simp only [Option.some.injEq, HandoffTarget.outgoing.injEq] at target
    obtain ⟨rfl, rfl⟩ := target
    exact ⟨by simp only [WordVersion.write, SourcePiece.output,
      Tile.Construction.Passes.Out.OutgoingEnvelope.tdn_output], rfl⟩
  · simp at target

/-- A literal route-list site of a completed registered TDN route has a registered writer. -/
theorem route_site_writer {finish : (simulator code hcode hseed).State}
    {history : SourceHistory code hcode hseed finish} {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) (p : history.NonseedOccurrence) (hp : history.rank p < N)
    (gate : Occurrence) (registered : (T.1 p hp).source = .outgoing gate)
    (hnot : NotOutStation gate.source)
    (last : gate.index.val + 1 = (gate.source.moves gate.frame.turn).length)
    (q : Position 3) (listed : q ∈ (gate.source.moves gate.frame.turn).map Prod.fst) :
    ∃ (a : history.NonseedOccurrence) (ha : history.rank a ≤ history.rank p) (w : Occurrence),
      (T.1 a (lt_of_le_of_lt ha hp)).source = .outgoing w ∧
      w.source.context = gate.source.context ∧ w.frame = gate.frame ∧
      w.position = gate.frame.place q := by
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp listed
  obtain ⟨index, hindex⟩ := List.mem_iff_get.mp hm
  obtain ⟨a, ha, w, hw, ws, wf, wpos⟩ :=
    completed_piece_writer T p hp gate registered hnot last index
  exact ⟨a, ha, w, hw, congrArg SourcePiece.context ws, wf, by rw [wpos, hindex]⟩

/-- The lower-first route entry at the exit guard (`q` false) or at the final cap (`q` true). -/
theorem lower_guard_entry (q : Prop) [Decidable q] :
    ∃ entry ∈ Tile.Construction.Passes.Tdn.RouteJ.eLo (decide q),
      entry.c = (if decide q then (31, 18, -6) else (31, 19, -7)) := by
  by_cases h : q
  · rw [decide_eq_true h, if_pos (Eq.refl true)]
    exact Tile.Construction.Passes.Tdn.IncomingExitCap.lower_cap_entry
  · rw [decide_eq_false h, if_neg Bool.false_ne_true]
    exact Tile.Construction.Passes.Tdn.IncomingExitCap.lower_exit_entry

/-- The exit/cap guard of segment `j` lies on the TDN route body. -/
theorem route_guard_mem (word : WordVersion) (pass : Fin 12) (parity : Bool) (turn : Fin 4)
    (j : Nat) (bound : j < word.bits.length) :
    pos 0 17 (-7) + Position.translate (pos (32 * (j : Int)) 0 0)
        (Tile.Construction.Passes.Delay.Driver.exitGuard (decide (j + 1 = word.bits.length))) ∈
      ((SourcePiece.tdnRoute word pass parity).moves turn).map Prod.fst := by
  obtain ⟨entry, member, position⟩ := lower_guard_entry (j + 1 = word.bits.length)
  let M := GlueLift.liftTile (d := 3) (Tile.Construction.Passes.Tdn.RouteJ.spellT pass parity)
  have hbody := Tile.Construction.Passes.Tdn.IncomingExitCap.lower_entry_route M word.bits.length j
      bound entry member
  simp only [SourcePiece.moves, List.map_map, Function.comp_def]
  refine List.mem_map.mpr ⟨_, hbody, ?_⟩
  change Tile.Construction.Passes.Out.BtermLiftJ.P (entry.c +
      Tile.Construction.Passes.Tdn.RouteJ.sh32 (j : Int)) = _
  rw [position]
  cases decide (j + 1 = word.bits.length) <;> funext d <;> fin_cases d <;>
    simp [Tile.Construction.Passes.Out.BtermLiftJ.P, Tile.Construction.Passes.Tdn.RouteJ.sh32,
        Tile.Construction.Passes.Delay.Driver.exitGuard,
      Position.translate, pos] <;> ring

variable {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

/-- **TDN strip writers.** -/
theorem tdn_strip_writers {raw : RawSkeleton history} {N : Nat} (T : Tower raw N)
    (p : history.NonseedOccurrence) (hp : history.rank p < N)
    (gate : Occurrence) (registered : (T.1 p hp).source = .outgoing gate)
    (word : WordVersion) (pass : Fin 12) (parity : Bool)
    (piece : gate.source = .tdnRoute word pass parity)
    (last : gate.index.val + 1 = (gate.source.moves gate.frame.turn).length)
    (context : RunContext) (frame : NativeFrame)
    (target : gate.source.handoff gate.frame = some (.outgoing context frame)) :
    StripWriters T p hp gate context frame := by
  obtain ⟨hbits, hframe⟩ := tdn_target gate word pass parity piece context frame target
  subst hframe
  have hnot : NotOutStation gate.source := by rw [piece]; trivial
  have nonempty : word.bits ≠ [] := by
    have h := gate.nonemptyWord
    rw [piece] at h
    exact h
  have hL : 0 < word.bits.length := List.length_pos_of_ne_nil nonempty
  intro need member notParent
  rcases strip_cases context.word _ member with ⟨column, hread | hexit⟩ | hcap | hstop | hpar
  · -- read: the native station key of the same column
    let col : Fin word.bits.length := ⟨column.val, hbits ▸ column.isLt⟩
    have hb : context.word.bits.get column = word.bits.get col :=
      Tile.Construction.Tower.PredCell.get_congr_list hbits column col rfl
    obtain ⟨index, hindex⟩ :=
      Tile.Construction.Passes.Tdn.IncomingReadGeometry.stationReadMove_index word pass parity col
          gate.frame.turn
    obtain ⟨a, ha, w, hw, ws, wf, wi⟩ :=
      route_station_writer T (tdnFamily (code := code) (hcode := hcode) (hseed := hseed)
        word pass parity) p hp gate registered hnot
        (fun r' hr' h => by simp only [IsEntry, hr', piece] at h)
        (fun b h => by
          rw [piece] at h
          cases h with
          | tdnReset _ _ _ c column => exact ⟨c, column, rfl⟩)
        col index
    refine ⟨a, le_of_lt ha, w, hw, by rw [ws, piece]; rfl, wf, ?_⟩
    rw [writer_position w _ gate.frame index ws wf wi]
    change gate.frame.place (((SourcePiece.tdnStation word pass parity col).moves
      gate.frame.turn).get index).1 = _
    have hlen : context.word.bits.length = word.bits.length := congrArg List.length hbits
    obtain ⟨cv, hcv⟩ : ∃ cv, column.val = cv := ⟨_, rfl⟩
    rw [hb, hcv] at hread
    rw [hindex, hread]
    simp only [Tile.Construction.Passes.Tdn.IncomingReadGeometry.stationReadMove]
    rw [Tile.Construction.Tower.PredSeams.frame_shift_place, hlen, ← hcv]
    congr 1
    rw [Tile.Construction.Passes.Fup.Links.columnOrigin_eq col.isLt]
    cases word.bits.get col <;> funext d <;> fin_cases d <;>
      simp [Tile.Construction.Native.KeyParams.keySourceCell,
          Tile.Construction.Passes.Delay.Driver.readGuard,
        Position.translate, pos, col] <;> ring
  · -- exit: the lower route entry of segment `column`
    have hlen : context.word.bits.length = word.bits.length := congrArg List.length hbits
    obtain ⟨cv, hcv⟩ : ∃ cv, column.val = cv := ⟨_, rfl⟩
    have hc : cv < word.bits.length := by rw [← hcv, ← hlen]; exact column.isLt
    rw [hcv] at hexit
    obtain ⟨a, ha, w, hw, ws, wf, wpos⟩ :=
      route_site_writer T p hp gate registered hnot last _
        (by rw [piece]; exact route_guard_mem word pass parity gate.frame.turn cv hc)
    refine ⟨a, ha, w, hw, ws, wf, ?_⟩
    rw [wpos, hexit]
    simp only []
    rw [Tile.Construction.Tower.PredSeams.frame_shift_place, hlen,
        Tile.Construction.Passes.Fup.Links.columnOrigin_eq hc]
  · -- cap: the final lower route entry
    have hc : word.bits.length - 1 < word.bits.length := by omega
    have hfinal : decide (word.bits.length - 1 + 1 = word.bits.length) = true := by
      simp only [decide_eq_true_eq]; omega
    have listed := route_guard_mem word pass parity gate.frame.turn (word.bits.length - 1) hc
    rw [hfinal] at listed
    obtain ⟨a, ha, w, hw, ws, wf, wpos⟩ :=
      route_site_writer T p hp gate registered hnot last _ (by rw [piece]; exact listed)
    refine ⟨a, ha, w, hw, ws, wf, ?_⟩
    have hlen : context.word.bits.length = word.bits.length := congrArg List.length hbits
    rw [wpos, hcap]
    simp only []
    rw [Tile.Construction.Tower.PredSeams.frame_shift_place, hlen,
        Tile.Construction.Passes.Fup.Links.columnOrigin_eq hc]
    rfl
  · -- stop: the route head marker
    obtain ⟨a, ha, w, hw, ws, wf, wpos⟩ :=
      route_site_writer T p hp gate registered hnot last _
        (by rw [piece]; exact Tile.Construction.Passes.Tdn.RouteWriters.route_marker_mem word pass
                parity gate.frame.turn)
    refine ⟨a, ha, w, hw, ws, wf, ?_⟩
    rw [wpos, hstop]
    simp only []
    rw [Tile.Construction.Tower.PredSeams.frame_shift_place]
    congr 1
    funext d
    fin_cases d <;> simp [pos]
  · subst hpar
    exact (notParent rfl).elim

end Tile.Construction.Passes.Tdn.StripWriters



end

-- source: Tile.Construction.Passes.Fan.OutReadStopCover
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.OutReadStopCover

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Checker.TreeStock (pos)

open Tile.Construction.Passes.Fan.StructuralGuide (Pt polyline axisSegment)

/-- Bay 0: the north-shifted end of the store terminal. -/
theorem store_zero_mem (p : Bool) (s : Tile.Construction.Passes.Fan.Core.State) (b : Bool) :
    pos 2 (Tile.Construction.Passes.Fan.StructuralExcursion.storedY
        (Tile.Construction.Passes.Fan.StructuralMachine.output s b).1) 0 ∈
      (Tile.Construction.Passes.Fan.Station.nativeStorePiece p s b).map Prod.fst := by
  have hraw : pos 2 (Tile.Construction.Passes.Fan.StructuralStore.sourceStoreY
      (Tile.Construction.Passes.Fan.StructuralMachine.output s b).1) 0 ∈
      (Tile.Construction.Passes.Fan.StructuralStore.rawStorePiece p s b).map Prod.fst := by
    unfold Tile.Construction.Passes.Fan.StructuralStore.rawStorePiece
    simp only [List.map_append, List.mem_append]
    right
    cases p <;> simp [Tile.Construction.Passes.Fan.StructuralStore.evenTerminal,
        Tile.Construction.Passes.Fan.StructuralStore.oddTerminal]
  obtain ⟨⟨q, t⟩, hmem, hq⟩ := List.mem_map.mp hraw
  simp only at hq
  subst hq
  rw [List.mem_map]
  refine ⟨(Tile.Construction.Passes.Fan.Station.northShift
      (Tile.Construction.Passes.Fan.StructuralStore.sourceStoreY
          (Tile.Construction.Passes.Fan.StructuralMachine.output s b).1)
      (pos 2 (Tile.Construction.Passes.Fan.StructuralStore.sourceStoreY
          (Tile.Construction.Passes.Fan.StructuralMachine.output s b).1) 0),
    Tile.Construction.Passes.Fan.Station.changedStoreTile p s b
      (pos 2 (Tile.Construction.Passes.Fan.StructuralStore.sourceStoreY
          (Tile.Construction.Passes.Fan.StructuralMachine.output s b).1) 0) t), ?_, ?_⟩
  · unfold Tile.Construction.Passes.Fan.Station.nativeStorePiece
    refine List.mem_flatMap.mpr ⟨_, hmem, ?_⟩
    dsimp only
    split_ifs <;> simp
  · cases (Tile.Construction.Passes.Fan.StructuralMachine.output s b).1 <;> funext d <;> fin_cases d <;>
      simp [Tile.Construction.Passes.Fan.Station.northShift,
          Tile.Construction.Passes.Fan.StructuralStore.sourceStoreY,
        Tile.Construction.Passes.Fan.StructuralExcursion.storedY, pos]

theorem excursion_mem (w : Tile.Construction.Passes.Fan.StructuralMachine.Output) (q : Pt)
    (h : q ∈ Tile.Construction.Passes.Fan.StructuralExcursion.excursionPoints w) (p : Bool)
        (s : Tile.Construction.Passes.Fan.Core.State)
    (b : Bool) (hw : Tile.Construction.Passes.Fan.StructuralMachine.output s b = w) :
    pos q.1 q.2.1 q.2.2 ∈ (Tile.Construction.Passes.Fan.StructuralExcursion.excursionPiece p s
        b).map Prod.fst := by
  subst hw
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp h
  unfold Tile.Construction.Passes.Fan.StructuralExcursion.excursionPiece
  rw [List.map_map, List.mem_map]
  refine ⟨i, List.mem_finRange _, ?_⟩
  simp only [Function.comp_apply, Tile.Construction.Passes.Fan.StructuralExcursion.excursionPoint]
  rw [← hi]
  rfl

/-- Bays 1 and 2: the excursion's store corners. -/
theorem store_one_mem (w : Tile.Construction.Passes.Fan.StructuralMachine.Output) :
    ((2 : Int), Tile.Construction.Passes.Fan.StructuralExcursion.storedY w.2.1, (-21 : Int)) ∈
      Tile.Construction.Passes.Fan.StructuralExcursion.excursionPoints w := by
  unfold Tile.Construction.Passes.Fan.StructuralExcursion.excursionPoints
  exact Tile.Construction.Passes.Delay.FinalCells.seg_mem _ 3
      (2, Tile.Construction.Passes.Fan.StructuralExcursion.approachY w.2.1, -21)
    (2, Tile.Construction.Passes.Fan.StructuralExcursion.storedY w.2.1, -21) rfl rfl _
    (Tile.Construction.Passes.Delay.FinalCells.y_mem _ _ _ _ _ (by
      cases w.2.1 <;> simp [Tile.Construction.Passes.Fan.StructuralExcursion.approachY,
          Tile.Construction.Passes.Fan.StructuralExcursion.storedY]))

theorem store_two_mem (w : Tile.Construction.Passes.Fan.StructuralMachine.Output) :
    ((2 : Int), Tile.Construction.Passes.Fan.StructuralExcursion.storedY w.2.2, (-42 : Int)) ∈
      Tile.Construction.Passes.Fan.StructuralExcursion.excursionPoints w := by
  unfold Tile.Construction.Passes.Fan.StructuralExcursion.excursionPoints
  exact Tile.Construction.Passes.Delay.FinalCells.seg_mem _ 7
      (2, Tile.Construction.Passes.Fan.StructuralExcursion.approachY w.2.2, -42)
    (2, Tile.Construction.Passes.Fan.StructuralExcursion.storedY w.2.2, -42) rfl rfl _
    (Tile.Construction.Passes.Delay.FinalCells.y_mem _ _ _ _ _ (by
      cases w.2.2 <;> simp [Tile.Construction.Passes.Fan.StructuralExcursion.approachY,
          Tile.Construction.Passes.Fan.StructuralExcursion.storedY]))

/-- **FAN station store cells.** Every bay's output bit is stored by the station. -/
theorem store_bay_mem (p : Bool) (s : Tile.Construction.Passes.Fan.Core.State) (b : Bool)
    (k : Fin 3) :
    pos 2 (Tile.Construction.Passes.Fan.StructuralExcursion.storedY
        (Tile.Construction.Passes.Fan.StructuralWord.bayBit k
            (Tile.Construction.Passes.Fan.StructuralMachine.output s b)))
            (Tile.Construction.Passes.Fan.Core.bayZ k) ∈
      (Tile.Construction.Passes.Fan.Station.stationPiece p s b).map Prod.fst := by
  unfold Tile.Construction.Passes.Fan.Station.stationPiece
      Tile.Construction.Passes.Fan.Station.nativeStationPiece
  simp only [List.map_append, List.mem_append]
  left; left
  fin_cases k
  · left; left; right
    simpa [Tile.Construction.Passes.Fan.StructuralWord.bayBit,
        Tile.Construction.Passes.Fan.Core.bayZ] using store_zero_mem p s b
  · left; right
    have h :=
        excursion_mem _ _ (store_one_mem (Tile.Construction.Passes.Fan.StructuralMachine.output s
        b)) p s b rfl
    simpa [Tile.Construction.Passes.Fan.StructuralWord.bayBit,
        Tile.Construction.Passes.Fan.Core.bayZ] using h
  · left; right
    have h :=
        excursion_mem _ _ (store_two_mem (Tile.Construction.Passes.Fan.StructuralMachine.output s
        b)) p s b rfl
    simpa [Tile.Construction.Passes.Fan.StructuralWord.bayBit,
        Tile.Construction.Passes.Fan.Core.bayZ] using h

/-- The FAN output at a column is the transition output at that column's state. -/
theorem fanRun_getElem (s : Tile.Construction.Passes.Fan.Core.State) (w : List Bool) (c : Nat)
    (hc : c < w.length) :
    (Tile.Construction.Passes.Fan.StructuralWord.fanRun s w).1[c]? =
      some (Tile.Construction.Passes.Fan.StructuralMachine.output
          (Tile.Construction.Passes.Fan.StructuralWord.fanRun s (w.take c)).2 (w[c]'hc)) := by
  have e : w = w.take c ++ (w[c]'hc) :: w.drop (c + 1) := by
    conv_lhs => rw [← List.take_append_drop c w]
    rw [List.drop_eq_getElem_cons hc]
  conv_lhs => rw [e]
  rw [Tile.Construction.Passes.Fan.StructuralWord.fanRun_append]
  have hl : (Tile.Construction.Passes.Fan.StructuralWord.fanRun s (w.take c)).1.length = c := by
    rw [Tile.Construction.Passes.Fan.OutgoingCoordinates.fanRun_length, List.length_take]; omega
  rw [List.getElem?_append_right (by omega), hl, Nat.sub_self]
  rfl

theorem stop_before_fork :
    ∀ (i : Fin (Tile.Construction.Passes.Fan.Route.headPoints (-1)).length) (k : Fin 3),
      Tile.Construction.Passes.Fan.Route.forkBay (-1)
        (Tile.Construction.Passes.Fan.Route.point (Tile.Construction.Passes.Fan.Route.headPoints
            (-1)) i) = some k →
      stopIndex k < i.val := by
  decide +kernel

theorem stop_point :
    ∀ k : Fin 3, (Tile.Construction.Passes.Fan.Route.headPoints (-1))[stopIndex k]? =
      some (-1, 25, Tile.Construction.Passes.Fan.Core.bayZ k + 4) := by
  decide +kernel

section Actual

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

open Tile.Construction.Passes.Cbp.MaterialStep

open Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Passes.Fan.OutgoingExitCapCover

open Tile.Construction.Passes.Fan.OutgoingCoordinates

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}

theorem fanReset_join_station {source : Dispatch.SourcePiece}
    (root : Dispatch.Root) (live : root.fanFinalState = .done)
    (join : Dispatch.PieceJoin source (.fanReset root live)) :
    ∃ column : Fin root.fanWord.bits.length,
      source = .fanStation root column ∧ column.val + 1 = root.fanWord.bits.length := by
  cases join with
  | fanReset _ c last _ => exact ⟨c, rfl, last⟩

theorem fanStation_join_previous {source : Dispatch.SourcePiece}
    (root : Dispatch.Root) (column : Fin root.fanWord.bits.length) (positive : 0 < column.val)
    (join : Dispatch.PieceJoin source (.fanStation root column)) :
    ∃ previous : Fin root.fanWord.bits.length,
      source = .fanStation root previous ∧ column.val = previous.val + 1 := by
  cases join with
  | fupFan _ _ _ _ first => omega
  | fanNext _ previous _ step => exact ⟨previous, rfl, step⟩

theorem fanReset_predecessor {before after : Dispatch.Occurrence}
    (root : Dispatch.Root) (live : root.fanFinalState = .done)
    (piece : after.source = .fanReset root live)
    (edge : Dispatch.SourceSuccessor before after) :
    before.source = .fanReset root live ∨
      ∃ column : Fin root.fanWord.bits.length,
        before.source = .fanStation root column ∧
        before.index.val + 1 = before.source.moves.length ∧
        column.val + 1 = root.fanWord.bits.length := by
  rcases edge.graph with ⟨source, index, choice⟩ | ⟨index, refinement, choice⟩ |
    ⟨join, last, first, choice⟩ | ⟨branch⟩
  · exact Or.inl (source.trans piece)
  · unfold Dispatch.PendingRefinement at refinement
    split at refinement
    next old p c t new p' c' t' parentSource childSource =>
      rw [piece] at childSource
      cases childSource
    · exact refinement.elim
  · rw [piece] at join
    obtain ⟨column, hsource, hcolumn⟩ := fanReset_join_station root live join
    exact Or.inr ⟨column, hsource, last, hcolumn⟩
  · unfold Dispatch.FanBranch at branch
    split at branch
    next old oldLive new newLive bay parentSource childSource =>
      rw [piece] at childSource
      cases childSource
    · exact branch.elim

theorem fanStation_predecessor {before after : Dispatch.Occurrence}
    (root : Dispatch.Root) (column : Fin root.fanWord.bits.length) (positive : 0 < column.val)
    (piece : after.source = .fanStation root column)
    (edge : Dispatch.SourceSuccessor before after) :
    before.source = .fanStation root column ∨
      ∃ previous : Fin root.fanWord.bits.length,
        before.source = .fanStation root previous ∧
        before.index.val + 1 = before.source.moves.length ∧
        column.val = previous.val + 1 := by
  rcases edge.graph with ⟨source, index, choice⟩ | ⟨index, refinement, choice⟩ |
    ⟨join, last, first, choice⟩ | ⟨branch⟩
  · exact Or.inl (source.trans piece)
  · unfold Dispatch.PendingRefinement at refinement
    split at refinement
    next old p c t new p' c' t' parentSource childSource =>
      rw [piece] at childSource
      cases childSource
    · exact refinement.elim
  · rw [piece] at join
    obtain ⟨previous, hsource, hstep⟩ := fanStation_join_previous root column positive join
    exact Or.inr ⟨previous, hsource, last, hstep⟩
  · unfold Dispatch.FanBranch at branch
    split at branch
    next old oldLive new newLive bay parentSource childSource =>
      rw [piece] at childSource
      cases childSource
    · exact branch.elim

variable {finish : (Tile.Construction.Tower.History.simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

/-- The actual reset descends to the completed last FAN station. -/
theorem fanReset_last_station {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) :
    ∀ (k : Nat) (terminal : history.NonseedOccurrence) (ht : history.rank terminal < N),
      history.rank terminal = k →
      ∀ (final : Dispatch.Occurrence), (T.1 terminal ht).source = .dispatch final →
      ∀ (root : Dispatch.Root) (live : root.fanFinalState = .done),
        final.source = .fanReset root live →
        ∃ (a : history.NonseedOccurrence) (ha : history.rank a < N)
          (before : Dispatch.Occurrence) (column : Fin root.fanWord.bits.length),
          history.rank a < history.rank terminal ∧
          (T.1 a ha).source = .dispatch before ∧
          before.source = .fanStation root column ∧
          before.index.val + 1 = before.source.moves.length ∧
          column.val + 1 = root.fanWord.bits.length := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro terminal ht hk final hregistered root live hpiece
    obtain ⟨-, ⟨-, hseedC, hbirthC⟩, -, -⟩ := T.2 terminal ht
    cases href : (raw.parent terminal).atom.ref with
    | seed seedPosition =>
      have initial := hseedC seedPosition href
      rw [hregistered] at initial
      simp only [AuthSource.Initial] at initial
    | birth rank =>
      obtain ⟨parent, hp, hrank, edge⟩ := hbirthC rank href
      have hpN : history.rank parent < N := lt_trans hp ht
      change AuthSourceEdge (.birth (history.rank terminal))
        (T.1 parent hpN).source (T.1 terminal ht).source at edge
      rw [hregistered] at edge
      generalize hparent : (T.1 parent hpN).source = parentSource at edge
      cases edge with
      | selectDispatch old choice after oldRoot oldPhase oldColumn oldTrace oldPiece
          body last word sender job version anchor side parity frame zero columnZero first
              pending =>
        rw [hpiece] at oldPiece
        cases oldPiece
      | dispatch before after successor =>
        rcases fanReset_predecessor root live hpiece successor with same | previous
        · obtain ⟨a, ha, writer, column, hlt, hreg, hsource, hlast, hcolumn⟩ :=
            ih (history.rank parent) (hk ▸ hp) parent hpN rfl before hparent root live same
          exact ⟨a, ha, writer, column, lt_trans hlt hp, hreg, hsource, hlast, hcolumn⟩
        · obtain ⟨column, hsource, hlast, hcolumn⟩ := previous
          exact ⟨parent, hpN, before, column, hp, hparent, hsource, hlast, hcolumn⟩

/-- Every strictly earlier FAN column has an actual completed ancestor. -/
theorem fanStation_earlier_column {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) :
    ∀ (k : Nat) (terminal : history.NonseedOccurrence) (ht : history.rank terminal < N),
      history.rank terminal = k →
      ∀ (final : Dispatch.Occurrence), (T.1 terminal ht).source = .dispatch final →
      ∀ (root : Dispatch.Root) (column target : Fin root.fanWord.bits.length),
        final.source = .fanStation root column → target.val < column.val →
        ∃ (a : history.NonseedOccurrence) (ha : history.rank a < N)
          (before : Dispatch.Occurrence),
          history.rank a < history.rank terminal ∧
          (T.1 a ha).source = .dispatch before ∧
          before.source = .fanStation root target ∧
          before.index.val + 1 = before.source.moves.length := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro terminal ht hk final hregistered root column target hpiece htarget
    obtain ⟨-, ⟨-, hseedC, hbirthC⟩, -, -⟩ := T.2 terminal ht
    cases href : (raw.parent terminal).atom.ref with
    | seed seedPosition =>
      have initial := hseedC seedPosition href
      rw [hregistered] at initial
      simp only [AuthSource.Initial] at initial
    | birth rank =>
      obtain ⟨parent, hp, hrank, edge⟩ := hbirthC rank href
      have hpN : history.rank parent < N := lt_trans hp ht
      change AuthSourceEdge (.birth (history.rank terminal))
        (T.1 parent hpN).source (T.1 terminal ht).source at edge
      rw [hregistered] at edge
      generalize hparent : (T.1 parent hpN).source = parentSource at edge
      cases edge with
      | selectDispatch old choice after oldRoot oldPhase oldColumn oldTrace oldPiece
          body last word sender job version anchor side parity frame zero columnZero first
              pending =>
        rw [hpiece] at oldPiece
        cases oldPiece
      | dispatch before after successor =>
        rcases fanStation_predecessor root column (by omega) hpiece successor with
          same | previous
        · obtain ⟨a, ha, writer, hlt, hreg, hsource, hlast⟩ :=
            ih (history.rank parent) (hk ▸ hp) parent hpN rfl before hparent
              root column target same htarget
          exact ⟨a, ha, writer, lt_trans hlt hp, hreg, hsource, hlast⟩
        · obtain ⟨previous, hsource, hlast, hstep⟩ := previous
          by_cases equal : target.val = previous.val
          · have indexEqual : target = previous := Fin.ext equal
            subst target
            exact ⟨parent, hpN, before, hp, hparent, hsource, hlast⟩
          · have targetBefore : target.val < previous.val := by omega
            obtain ⟨a, ha, writer, hlt, hreg, hsource, hlast⟩ :=
              ih (history.rank parent) (hk ▸ hp) parent hpN rfl before hparent
                root previous target hsource targetBefore
            exact ⟨a, ha, writer, lt_trans hlt hp, hreg, hsource, hlast⟩

/-- Every FAN column of an actual reset is an actual completed station before it. -/
theorem fanReset_completed_station {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) (terminal : history.NonseedOccurrence) (ht : history.rank terminal < N)
    (final : Dispatch.Occurrence) (registered : (T.1 terminal ht).source = .dispatch final)
    (root : Dispatch.Root) (live : root.fanFinalState = .done)
    (piece : final.source = .fanReset root live) (target : Fin root.fanWord.bits.length) :
    ∃ (a : history.NonseedOccurrence) (ha : history.rank a < N)
      (before : Dispatch.Occurrence),
      history.rank a < history.rank terminal ∧
      (T.1 a ha).source = .dispatch before ∧
      before.source = .fanStation root target ∧
      before.index.val + 1 = before.source.moves.length := by
  obtain ⟨a, ha, before, column, hlt, hreg, hsource, hlast, hcolumn⟩ :=
    fanReset_last_station T _ terminal ht rfl final registered root live piece
  by_cases equal : target.val = column.val
  · have e : target = column := Fin.ext equal
    subst e
    exact ⟨a, ha, before, hlt, hreg, hsource, hlast⟩
  · obtain ⟨a', ha', before', hlt', hreg', hsource', hlast'⟩ :=
      fanStation_earlier_column T _ a ha rfl before hreg root column target hsource
        (by have := target.isLt; omega)
    exact ⟨a', ha', before', lt_trans hlt' hlt, hreg', hsource', hlast'⟩

/-- The FAN recipe from an actual earlier same-root writer at the need site. -/
theorem fan_cover_of_writer {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) (c : history.NonseedOccurrence) (hc : history.rank c = N)
    (after : Occurrence) (g : history.NonseedOccurrence)
    (hg : history.rank g < history.rank c) (gate : Dispatch.Occurrence)
    (gateRegistered : (prevOf T c hc g hg).source = .dispatch gate)
    (root : Dispatch.Root) (live : root.fanFinalState = .done) (bay : Fin 3)
    (gateSource : gate.source = .fanGate root live bay)
    (word : after.source.context.word = root.bayWord bay gate.parent)
    (runKind : after.source.context.kind = .out root.side (!root.fanParity))
    (frame : after.frame = root.bayFrame bay)
    (need : Need) (a : history.NonseedOccurrence) (ha : history.rank a < history.rank c)
    (writer : Dispatch.Occurrence)
    (writerReg : (prevOf T c hc a ha).source = .dispatch writer)
    (allowed : FanWriter root writer.source) (site : writer.position = need.position) :
    Nonempty (SourceCover (prevOf T c hc) (.outgoing after.source.context after.frame) need) := by
  let recipe : Recipe code hcode hseed (.outgoing after.source.context after.frame) need :=
    .fanOutgoing after.source.context after.frame need gate writer root live bay
      gateSource word runKind frame allowed site
  refine ⟨{ recipe := recipe, writer := ?_, auxiliary := ?_ }⟩
  · intro source equal
    change some (AuthSource.dispatch writer) = some source at equal
    cases equal
    exact ⟨a, ha, writerReg⟩
  · intro source member
    change source ∈ [AuthSource.dispatch gate] at member
    simp only [List.mem_singleton] at member
    subst source
    exact ⟨g, hg, gateRegistered⟩

/-- **FAN → OUT read, stop, exit and cap.** -/
theorem fan_nonparent_cover {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) (c : history.NonseedOccurrence) (hc : history.rank c = N)
    (after : Occurrence) (g : history.NonseedOccurrence)
    (hg : history.rank g < history.rank c) (gate : Dispatch.Occurrence)
    (gateRegistered : (prevOf T c hc g hg).source = .dispatch gate)
    (successor : Dispatch.OutgoingSuccessor gate after)
    (need : Need)
    (member : need ∈ needs hcode hseed (.outgoing after.source.context after.frame))
    (notParent : need.kind ≠ .parent) :
    Nonempty (SourceCover (prevOf T c hc) (.outgoing after.source.context after.frame) need) := by
  obtain ⟨root, live, bay, gateSource, word, runKind, frame⟩ :=
    fan_outgoing_join_data successor
  have hgN : history.rank g < N := hc ▸ hg
  have gateReg : (T.1 g hgN).source = .dispatch gate := gateRegistered
  obtain ⟨h, hh, head, headBefore, headReg, headSource, parentRef, i, hi, fork⟩ :=
    actual_fanGate_head T g hgN gate gateReg root live bay gateSource
  obtain ⟨r, hr, reset, resetBefore, resetReg, resetSource, last⟩ :=
    actual_fanHead_completed_reset T (history.rank h) h hh rfl head headReg
      root live headSource
  have inStrip : need ∈ strip (root.bayWord bay gate.parent) (root.bayFrame bay) := by
    have original : need ∈ strip after.source.context.word after.frame := by
      simpa only [needs] using member
    rw [word, frame] at original
    exact original
  have cover := fan_cover_of_writer T c hc after g hg gate gateRegistered root live bay
    gateSource word runKind frame need
  rcases Tile.Construction.Passes.Out.OutgoingStripCover.strip_cases _ _ inStrip with
    ⟨column, hneed | hneed⟩ | hneed | hneed | hneed
  · -- read: the store cell of the completed FAN station of that column
    obtain ⟨cv, hcv⟩ : ∃ cv, column.val = cv := ⟨_, rfl⟩
    have hc' : cv < root.fanWord.bits.length := by
      rw [← hcv, ← bayWord_length root bay gate.parent]; exact column.isLt
    obtain ⟨s, hs, station, stationBefore, stationReg, stationSource, stationLast⟩ :=
      fanReset_completed_station T r hr reset resetReg root live resetSource ⟨cv, hc'⟩
    have hbit : (root.bayWord bay gate.parent).bits.get column =
        Tile.Construction.Passes.Fan.StructuralWord.bayBit bay
            (Tile.Construction.Passes.Fan.StructuralMachine.output (root.fanStateAt cv)
          (root.fanWord.bits[cv]'hc')) := by
      have e := fanRun_getElem Tile.Construction.Passes.Fan.StructuralWord.fanInit root.fanWord.bits
          cv hc'
      have e2 : ((Tile.Construction.Passes.Fan.StructuralWord.fanRun
          Tile.Construction.Passes.Fan.StructuralWord.fanInit
          root.fanWord.bits).1)[column.val]? =
              some (Tile.Construction.Passes.Fan.StructuralMachine.output (root.fanStateAt cv)
          (root.fanWord.bits[cv]'hc')) := by rw [hcv]; exact e
      have e3 : ((Tile.Construction.Passes.Fan.StructuralWord.fanRun
          Tile.Construction.Passes.Fan.StructuralWord.fanInit
          root.fanWord.bits).1.map (Tile.Construction.Passes.Fan.StructuralWord.bayBit
              bay))[column.val]? =
          some (Tile.Construction.Passes.Fan.StructuralWord.bayBit bay
              (Tile.Construction.Passes.Fan.StructuralMachine.output (root.fanStateAt cv)
            (root.fanWord.bits[cv]'hc'))) := by
        rw [List.getElem?_map, e2]; rfl
      simp only [List.get_eq_getElem, Dispatch.Root.bayWord, WordVersion.write]
      exact Option.some.inj ((List.getElem?_eq_getElem _).symm.trans e3)
    obtain ⟨m0, hm0, hm0eq⟩ := List.mem_map.mp (store_bay_mem root.fanParity (root.fanStateAt cv)
      (root.fanWord.bits[cv]'hc') bay)
    have listed : need.position ∈ station.source.moves.map (fun m => station.frame.place m.1) := by
      change need.position ∈ station.source.moves.map (fun m => station.source.frame.place m.1)
      rw [stationSource]
      refine List.mem_map.mpr ⟨(Position.translate (stationOrigin
        (Tile.Construction.Passes.Fan.Driver.fanDriver root.fanParity) root.fanWord.bits.length cv)
            m0.1,
        Dispatch.fanTile root.side m0.2), ?_, ?_⟩
      · exact List.mem_map.mpr ⟨m0, hm0, rfl⟩
      · rw [hneed]
        change root.fanFrame.place _ = (root.fanFrame.shift
            (pos 0 17 (Tile.Construction.Passes.Fan.Core.bayZ bay))).place _
        rw [Tile.Construction.Tower.PredCell.shift_place, hbit, hm0eq, hcv, bayWord_length,
          Tile.Construction.Passes.Fup.Links.stationOrigin_pos rfl hc', columnOrigin_eq _ _ hc']
        congr 1
        cases (Tile.Construction.Passes.Fan.StructuralWord.bayBit bay
            (Tile.Construction.Passes.Fan.StructuralMachine.output (root.fanStateAt cv)
          (root.fanWord.bits[cv]'hc'))) <;> funext axis <;> fin_cases axis <;>
          simp [Position.translate, pos, Tile.Construction.Passes.Fan.StructuralExcursion.storedY,
            Tile.Construction.Passes.Delay.Driver.readGuard] <;> omega
    have allowed : FanWriter root station.source := by rw [stationSource]; rfl
    obtain ⟨a, haN, writer, noLater, writerReg, writerSource, writerSite⟩ :=
      completed_fan_writer T s hs station stationReg root allowed stationLast need.position listed
    have ha : history.rank a < history.rank c :=
      lt_of_le_of_lt noLater (lt_trans stationBefore (lt_trans resetBefore
          (lt_trans headBefore hg)))
    exact cover a ha writer writerReg (writerSource ▸ allowed) writerSite
  · -- exit: the completed reset
    have kind : match need.kind with | .exit _ _ | .cap => True | _ => False := by
      rw [hneed]; trivial
    have resetMember :=
        Tile.Construction.Passes.Fan.OutgoingExitCapGeometry.bay_exit_cap_reset_member root live bay
      gate.parent need inStrip kind
    have listed : need.position ∈ reset.source.moves.map (fun m => reset.frame.place m.1) := by
      change need.position ∈ reset.source.moves.map (fun m => reset.source.frame.place m.1)
      rw [resetSource]
      exact resetMember
    have allowed : FanWriter root reset.source := by rw [resetSource]; rfl
    obtain ⟨a, haN, writer, noLater, writerReg, writerSource, writerSite⟩ :=
      completed_fan_writer T r hr reset resetReg root allowed last need.position listed
    have ha : history.rank a < history.rank c :=
      lt_of_le_of_lt noLater (lt_trans resetBefore (lt_trans headBefore hg))
    exact cover a ha writer writerReg (writerSource ▸ allowed) writerSite
  · -- cap: the completed reset
    have kind : match need.kind with | .exit _ _ | .cap => True | _ => False := by
      rw [hneed]; trivial
    have resetMember :=
        Tile.Construction.Passes.Fan.OutgoingExitCapGeometry.bay_exit_cap_reset_member root live bay
      gate.parent need inStrip kind
    have listed : need.position ∈ reset.source.moves.map (fun m => reset.frame.place m.1) := by
      change need.position ∈ reset.source.moves.map (fun m => reset.source.frame.place m.1)
      rw [resetSource]
      exact resetMember
    have allowed : FanWriter root reset.source := by rw [resetSource]; rfl
    obtain ⟨a, haN, writer, noLater, writerReg, writerSource, writerSite⟩ :=
      completed_fan_writer T r hr reset resetReg root allowed last need.position listed
    have ha : history.rank a < history.rank c :=
      lt_of_le_of_lt noLater (lt_trans resetBefore (lt_trans headBefore hg))
    exact cover a ha writer writerReg (writerSource ▸ allowed) writerSite
  · -- stop: the head corner before the bay's fork
    have hlt := stop_before_fork i bay fork
    have hpt := stop_point bay
    have hl2 : stopIndex bay < (Tile.Construction.Passes.Fan.Route.headPoints (-1)).length := by
      have := i.isLt; omega
    have hpt' : (Tile.Construction.Passes.Fan.Route.headPoints (-1))[stopIndex bay]'hl2 =
        (-1, 25, Tile.Construction.Passes.Fan.Core.bayZ bay + 4) := by
      rw [List.getElem?_eq_getElem hl2] at hpt
      exact Option.some.inj hpt
    have hL : head.source.moves = Dispatch.fanHead root.side root.fanParity := by
      rw [headSource]; rfl
    have prior : need.position ∈ (AuthSource.dispatch (code := code) (hcode := hcode)
        (hseed := hseed) head).prior := by
      change need.position ∈ (head.source.moves.take head.index.val).map
        (fun m => head.frame.place m.1)
      generalize hk : head.index.val = k
      rw [hi] at hk
      subst hk
      rw [hL]
      have hj : stopIndex bay <
          ((Dispatch.fanHead root.side root.fanParity).take i.val).length := by
        simp only [Dispatch.fanHead, List.length_take, List.length_map, List.length_finRange]
        omega
      refine List.mem_map.mpr ⟨_, List.getElem_mem hj, ?_⟩
      rw [hneed]
      change head.source.frame.place _ = _
      rw [headSource, bay_stop_coordinate]
      change root.fanFrame.place _ = root.fanFrame.place _
      congr 1
      simp only [List.getElem_take, Dispatch.fanHead, List.getElem_map, List.getElem_finRange,
        Tile.Construction.Passes.Fan.Route.point, Fin.getElem_fin]
      first
        | (rw [hpt']; rfl)
        | (simp only [Fin.val_cast] ; rw [hpt']; rfl)
        | (simp [hpt'])
        | fail "G"
    have allowed : FanWriter root head.source := by rw [headSource]; rfl
    obtain ⟨a, haN, writer, earlier, writerReg, writerSource, writerSite⟩ :=
      fan_prior_writer T (history.rank h) h hh rfl head headReg root allowed need.position prior
    have ha : history.rank a < history.rank c := lt_trans earlier (lt_trans headBefore hg)
    exact cover a ha writer writerReg (writerSource ▸ allowed) writerSite
  · exact (notParent (by rw [hneed])).elim

end Actual

end Tile.Construction.Passes.Fan.OutReadStopCover



end

-- source: Tile.Construction.Passes.Tdm.StripWriters
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdm.StripWriters

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Checker.TreeStock (pos)

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

open Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

open Tile.Construction.Passes.Cbp.MaterialStep

open Tile.Construction.Passes.Out.OutgoingPassWriters

open Tile.Construction.Passes.Out.OutgoingStationChain

open Tile.Construction.Passes.Out.OutgoingStripCover

open Tile.Construction.Passes.Tdn.StripWriters

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}

/-- Both TDM handoffs keep the word bits and shift by `(0,17,-7)`. -/
theorem tdm_target (gate : Occurrence) (word : WordVersion) (pass : Fin 3) (mode parity : Bool)
    (piece : gate.source = .tdmRoute word pass mode parity)
    (context : RunContext) (frame : NativeFrame)
    (target : gate.source.handoff gate.frame = some (.outgoing context frame)) :
    context.word.bits = word.bits ∧ frame = gate.frame.shift (pos 0 17 (-7)) := by
  rw [piece] at target
  simp only [SourcePiece.handoff] at target
  split at target
  · simp only [Option.some.injEq, HandoffTarget.outgoing.injEq] at target
    obtain ⟨rfl, rfl⟩ := target
    exact ⟨by simp only [WordVersion.write, SourcePiece.output,
      Tile.Construction.Passes.Delay.Generation.tdm_output], rfl⟩
  · simp only [Option.some.injEq, HandoffTarget.outgoing.injEq] at target
    obtain ⟨rfl, rfl⟩ := target
    exact ⟨by simp only [DelayRun.word, Tile.Construction.Passes.Delay.Word.stageRow,
        WordVersion.write,
      SourcePiece.output, Tile.Construction.Passes.Delay.Generation.tdm_output], rfl⟩

/-- The exit/cap guard of segment `j` lies on the TDM route body. -/
theorem route_guard_mem (word : WordVersion) (pass : Fin 3) (mode parity : Bool) (turn : Fin 4)
    (j : Nat) (bound : j < word.bits.length) :
    pos 0 17 (-7) + Position.translate (pos (32 * (j : Int)) 0 0)
        (Tile.Construction.Passes.Delay.Driver.exitGuard (decide (j + 1 = word.bits.length))) ∈
      ((SourcePiece.tdmRoute word pass mode parity).moves turn).map Prod.fst := by
  obtain ⟨entry, member, position⟩ := lower_guard_entry (j + 1 = word.bits.length)
  let M := GlueLift.liftTile (d := 3) (tdmRouteSpell pass mode parity)
  have hbody := Tile.Construction.Passes.Tdn.IncomingExitCap.lower_entry_route M word.bits.length j
      bound entry member
  simp only [SourcePiece.moves, List.map_map, Function.comp_def]
  refine List.mem_map.mpr ⟨_, hbody, ?_⟩
  change Tile.Construction.Passes.Out.BtermLiftJ.P (entry.c +
      Tile.Construction.Passes.Tdn.RouteJ.sh32 (j : Int)) = _
  rw [position]
  cases decide (j + 1 = word.bits.length) <;> funext d <;> fin_cases d <;>
    simp [Tile.Construction.Passes.Out.BtermLiftJ.P, Tile.Construction.Passes.Tdn.RouteJ.sh32,
        Tile.Construction.Passes.Delay.Driver.exitGuard,
      Position.translate, pos] <;> ring

/-- The inherited head marker lies on every TDM route body. -/
theorem route_marker_mem (word : WordVersion) (pass : Fin 3) (mode parity : Bool)
    (turn : Fin 4) :
    pos (-1) 25 (-3) ∈ ((SourcePiece.tdmRoute word pass mode parity).moves turn).map Prod.fst := by
  obtain ⟨entry, member, position, _⟩ := Tile.Construction.Passes.Tdn.RouteJ.marker_ent
  let mapTile := GlueLift.liftTile (d := 3) (tdmRouteSpell pass mode parity)
  have hbody : Tile.Construction.Passes.Tdn.RouteJ.mvS mapTile
      (Tile.Construction.Passes.Tdn.RouteJ.sh32 0) entry ∈
      Tile.Construction.Passes.Tdn.RouteJ.routeBody mapTile word.bits.length :=
    List.mem_append_right _ (List.mem_append_right _
      (List.mem_map.mpr ⟨entry, member, rfl⟩))
  simp only [SourcePiece.moves, List.map_map, Function.comp_def]
  refine List.mem_map.mpr ⟨_, hbody, ?_⟩
  simp only [Tile.Construction.Passes.Tdn.RouteJ.mvS, position,
      Tile.Construction.Passes.Tdn.RouteJ.sh32_zero, add_zero] <;> rfl

/-- The raw TDM store cell `(2, sourceStoreY b, 0)`. -/
theorem store_cell_mem (j : Tile.Construction.Passes.Tdm.Core.Pass) (mode p b : Bool) :
    pos 2 (Tile.Construction.Passes.Tdm.North.sourceStoreY b) 0 ∈
      (Tile.Construction.Passes.Tdm.North.rawNative j mode p b).map Prod.fst := by
  cases p <;>
    simp [Tile.Construction.Passes.Tdm.North.rawNative, Tile.Construction.Passes.Tdm.North.store]

/-- The native north17 patch keeps every raw cell, north-shifted. -/
theorem native_cell_mem (j : Tile.Construction.Passes.Tdm.Core.Pass) (mode p b : Bool)
    (q : Position 3)
    (h : q ∈ (Tile.Construction.Passes.Tdm.North.rawNative j mode p b).map Prod.fst) :
    Tile.Construction.Passes.Tdm.North.northShift (Tile.Construction.Passes.Tdm.North.sourceStoreY
        b) q ∈
      (Tile.Construction.Passes.Tdm.North.nativeStation j mode p b).map Prod.fst := by
  obtain ⟨⟨q', t⟩, hm, rfl⟩ := List.mem_map.mp h
  unfold Tile.Construction.Passes.Tdm.North.nativeStation
  rw [List.map_flatMap]
  refine List.mem_flatMap.mpr ⟨(q', t), hm, ?_⟩
  dsimp only
  split_ifs <;> simp

/-- The outer shear keeps every native cell, outer-shifted. -/
theorem station_cell_mem (j : Tile.Construction.Passes.Tdm.Core.Pass) (mode p b : Bool)
    (q : Position 3)
    (h : q ∈ (Tile.Construction.Passes.Tdm.North.nativeStation j mode p b).map Prod.fst) :
    Tile.Construction.Passes.Tdm.StationShear.outerShift q ∈
      (Tile.Construction.Passes.Out.OutgoingSource.tdmStation j mode p b).map Prod.fst := by
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp h
  unfold Tile.Construction.Passes.Out.OutgoingSource.tdmStation
  refine List.mem_map.mpr ⟨Tile.Construction.Passes.Tdm.StationShear.outerBaseMove j mode p b m,
    List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨m, hm, ?_⟩)), rfl⟩
  dsimp only
  split_ifs <;> simp

/-- **The TDM read key** is the native key cell. -/
theorem key_cell_mem (j : Tile.Construction.Passes.Tdm.Core.Pass) (mode p b : Bool) :
    Tile.Construction.Native.KeyParams.keySourceCell b ∈
      (Tile.Construction.Passes.Out.OutgoingSource.tdmStation j mode p b).map Prod.fst := by
  have h := station_cell_mem j mode p b _ (native_cell_mem j mode p b _ (store_cell_mem j mode p b))
  have e : Tile.Construction.Passes.Tdm.StationShear.outerShift
      (Tile.Construction.Passes.Tdm.North.northShift
      (Tile.Construction.Passes.Tdm.North.sourceStoreY b)
          (pos 2 (Tile.Construction.Passes.Tdm.North.sourceStoreY b) 0)) =
      Tile.Construction.Native.KeyParams.keySourceCell b := by
    cases b <;> funext d <;> fin_cases d <;>
      simp [Tile.Construction.Passes.Tdm.StationShear.outerShift,
          Tile.Construction.Passes.Tdm.North.northShift,
        Tile.Construction.Passes.Tdm.North.sourceStoreY,
            Tile.Construction.Native.KeyParams.keySourceCell, pos]
  rwa [e] at h

/-- The read key move of a TDM column station, as a literal source index. -/
theorem station_key_index (word : WordVersion) (pass : Fin 3) (mode parity : Bool)
    (column : Fin word.bits.length) (turn : Fin 4) :
    ∃ index : Fin ((SourcePiece.tdmStation word pass mode parity column).moves turn).length,
      (((SourcePiece.tdmStation word pass mode parity column).moves turn).get index).1 =
        Position.translate (columnOrigin word.bits.length column.val)
          (Tile.Construction.Native.KeyParams.keySourceCell (word.bits.get column)) := by
  have h := key_cell_mem pass mode parity (word.bits[column.val]'column.isLt)
  obtain ⟨m, hm, hq⟩ := List.mem_map.mp h
  have member : (Position.translate (columnOrigin word.bits.length column.val) m.1,
      plainTile turn m.2) ∈ (SourcePiece.tdmStation word pass mode parity column).moves turn := by
    simp only [SourcePiece.moves, shiftMoves, List.map_map, Function.comp_def]
    exact List.mem_map.mpr ⟨m, hm, rfl⟩
  obtain ⟨index, hindex⟩ := List.mem_iff_get.mp member
  refine ⟨index, ?_⟩
  rw [hindex]
  simp only [hq, List.get_eq_getElem]

variable {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

/-- **TDM strip writers.** -/
theorem tdm_strip_writers {raw : RawSkeleton history} {N : Nat} (T : Tower raw N)
    (p : history.NonseedOccurrence) (hp : history.rank p < N)
    (gate : Occurrence) (registered : (T.1 p hp).source = .outgoing gate)
    (word : WordVersion) (pass : Fin 3) (mode parity : Bool)
    (piece : gate.source = .tdmRoute word pass mode parity)
    (last : gate.index.val + 1 = (gate.source.moves gate.frame.turn).length)
    (context : RunContext) (frame : NativeFrame)
    (target : gate.source.handoff gate.frame = some (.outgoing context frame)) :
    StripWriters T p hp gate context frame := by
  obtain ⟨hbits, hframe⟩ := tdm_target gate word pass mode parity piece context frame target
  subst hframe
  have hnot : NotOutStation gate.source := by rw [piece]; trivial
  have nonempty : word.bits ≠ [] := by
    have h := gate.nonemptyWord
    rw [piece] at h
    exact h
  have hL : 0 < word.bits.length := List.length_pos_of_ne_nil nonempty
  have hlen : context.word.bits.length = word.bits.length := congrArg List.length hbits
  intro need member notParent
  rcases strip_cases context.word _ member with ⟨column, hread | hexit⟩ | hcap | hstop | hpar
  · -- read: the TDM station key of the same column
    let col : Fin word.bits.length := ⟨column.val, hbits ▸ column.isLt⟩
    have hb : context.word.bits.get column = word.bits.get col :=
      Tile.Construction.Tower.PredCell.get_congr_list hbits column col rfl
    obtain ⟨index, hindex⟩ := station_key_index word pass mode parity col gate.frame.turn
    obtain ⟨a, ha, w, hw, ws, wf, wi⟩ :=
      route_station_writer T (tdmFamily (code := code) (hcode := hcode) (hseed := hseed)
        word pass mode parity) p hp gate registered hnot
        (fun r' hr' h => by simp only [IsEntry, hr', piece] at h)
        (fun b h => by
          rw [piece] at h
          cases h with
          | tdmReset _ _ _ _ c column => exact ⟨c, column, rfl⟩)
        col index
    refine ⟨a, le_of_lt ha, w, hw, by rw [ws, piece]; rfl, wf, ?_⟩
    rw [writer_position w _ gate.frame index ws wf wi]
    change gate.frame.place (((SourcePiece.tdmStation word pass mode parity col).moves
      gate.frame.turn).get index).1 = _
    obtain ⟨cv, hcv⟩ : ∃ cv, column.val = cv := ⟨_, rfl⟩
    rw [hb, hcv] at hread
    rw [hindex, hread]
    simp only []
    rw [Tile.Construction.Tower.PredSeams.frame_shift_place, hlen, ← hcv]
    congr 1
    rw [Tile.Construction.Passes.Fup.Links.columnOrigin_eq col.isLt]
    cases word.bits.get col <;> funext d <;> fin_cases d <;>
      simp [Tile.Construction.Native.KeyParams.keySourceCell,
          Tile.Construction.Passes.Delay.Driver.readGuard,
        Position.translate, pos, col] <;> ring
  · -- exit: the lower route entry of segment `column`
    obtain ⟨cv, hcv⟩ : ∃ cv, column.val = cv := ⟨_, rfl⟩
    have hc : cv < word.bits.length := by rw [← hcv, ← hlen]; exact column.isLt
    rw [hcv] at hexit
    obtain ⟨a, ha, w, hw, ws, wf, wpos⟩ :=
      route_site_writer T p hp gate registered hnot last _
        (by rw [piece]; exact route_guard_mem word pass mode parity gate.frame.turn cv hc)
    refine ⟨a, ha, w, hw, ws, wf, ?_⟩
    rw [wpos, hexit]
    simp only []
    rw [Tile.Construction.Tower.PredSeams.frame_shift_place, hlen,
        Tile.Construction.Passes.Fup.Links.columnOrigin_eq hc]
  · -- cap: the final lower route entry
    have hc : word.bits.length - 1 < word.bits.length := by omega
    have hfinal : decide (word.bits.length - 1 + 1 = word.bits.length) = true := by
      simp only [decide_eq_true_eq]; omega
    have listed := route_guard_mem word pass mode parity gate.frame.turn (word.bits.length - 1) hc
    rw [hfinal] at listed
    obtain ⟨a, ha, w, hw, ws, wf, wpos⟩ :=
      route_site_writer T p hp gate registered hnot last _ (by rw [piece]; exact listed)
    refine ⟨a, ha, w, hw, ws, wf, ?_⟩
    rw [wpos, hcap]
    simp only []
    rw [Tile.Construction.Tower.PredSeams.frame_shift_place, hlen,
        Tile.Construction.Passes.Fup.Links.columnOrigin_eq hc]
    rfl
  · -- stop: the route head marker
    obtain ⟨a, ha, w, hw, ws, wf, wpos⟩ :=
      route_site_writer T p hp gate registered hnot last _
        (by rw [piece]; exact route_marker_mem word pass mode parity gate.frame.turn)
    refine ⟨a, ha, w, hw, ws, wf, ?_⟩
    rw [wpos, hstop]
    simp only []
    rw [Tile.Construction.Tower.PredSeams.frame_shift_place]
    congr 1
    funext d
    fin_cases d <;> simp [pos]
  · subst hpar
    exact (notParent rfl).elim

end Tile.Construction.Passes.Tdm.StripWriters



end

-- source: Tile.Construction.Passes.Lift.CopyStripWriters
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.CopyStripWriters

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Checker.TreeStock (pos)

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

open Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

open Tile.Construction.Passes.Cbp.MaterialStep

open Tile.Construction.Passes.Out.OutgoingPassWriters

open Tile.Construction.Passes.Out.OutgoingStripCover Tile.Construction.Passes.Tdn.StripWriters

open Tile.Construction.Passes.Lift.PassCells

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

/-- **Single completed piece.** If every non-parent cell of the target strip, in gate-frame local
coordinates `v + ·`, is a cell of the gate's own completed piece, the gate's pass writes the
strip. -/
theorem single_piece_strip_writers {raw : RawSkeleton history} {N : Nat} (T : Tower raw N)
    (p : history.NonseedOccurrence) (hp : history.rank p < N)
    (gate : Occurrence) (registered : (T.1 p hp).source = .outgoing gate)
    (hnot : NotOutStation gate.source)
    (last : gate.index.val + 1 = (gate.source.moves gate.frame.turn).length)
    (context : RunContext) (v : Position 3)
    (hread : ∀ c : Fin context.word.bits.length,
      v + Position.translate (columnOrigin context.word.bits.length c.val)
        (Tile.Construction.Passes.Delay.Driver.readGuard (context.word.bits.get c)) ∈
          (gate.source.moves gate.frame.turn).map Prod.fst)
    (hexit : ∀ c : Fin context.word.bits.length,
      v + Position.translate (columnOrigin context.word.bits.length c.val)
        (Tile.Construction.Passes.Delay.Driver.exitGuard (decide
            (c.val + 1 = context.word.bits.length))) ∈
          (gate.source.moves gate.frame.turn).map Prod.fst)
    (hcap : v + Position.translate
        (columnOrigin context.word.bits.length (context.word.bits.length - 1)) (pos 31 1 1) ∈
          (gate.source.moves gate.frame.turn).map Prod.fst)
    (hstop : v + pos (-1) 8 4 ∈ (gate.source.moves gate.frame.turn).map Prod.fst) :
    StripWriters T p hp gate context (gate.frame.shift v) := by
  intro need member notParent
  have site : ∀ q, q ∈ (gate.source.moves gate.frame.turn).map Prod.fst →
      ∀ local_, need.position = (gate.frame.shift v).place local_ → v + local_ = q →
      ∃ (a : history.NonseedOccurrence) (ha : history.rank a ≤ history.rank p)
          (writer : Occurrence),
        (T.1 a (lt_of_le_of_lt ha hp)).source = .outgoing writer ∧
        writer.source.context = gate.source.context ∧ writer.frame = gate.frame ∧
        writer.position = need.position := by
    intro q hq local_ hneed hq'
    obtain ⟨a, ha, w, hw, ws, wf, wpos⟩ := route_site_writer T p hp gate registered hnot last q hq
    refine ⟨a, ha, w, hw, ws, wf, ?_⟩
    rw [wpos, hneed, Tile.Construction.Tower.PredSeams.frame_shift_place, hq']
  rcases strip_cases context.word _ member with ⟨column, hr | he⟩ | hc | hs | hpar
  · exact site _ (hread column) _ (by rw [hr]) rfl
  · exact site _ (hexit column) _ (by rw [he]) rfl
  · exact site _ hcap _ (by rw [hc]) rfl
  · exact site _ hstop _ (by rw [hs]) rfl
  · subst hpar
    exact (notParent rfl).elim

/-- The LIFT₁ station of column `c` lies in the station run, at its actual control. -/
theorem stationRun_mem (p : Tile.Construction.Passes.Delay.Control.Parity) :
    ∀ (bits : List Bool) (s : Tile.Construction.Passes.Lift.Lft1Control.State) (i c : Nat)
        (hc : c < bits.length)
      (m : Tile.Construction.Passes.Lift.Lft1Shear.Move),
      m ∈ Tile.Construction.Passes.Lift.Lft1Shear.stationAt p (liftAt s bits c) (bits[c]'hc)
          (i + c) →
      m ∈ (Tile.Construction.Passes.Lift.Lft1Shear.stationRun p s i bits).1
  | [], _, _, c, hc, _, _ => absurd hc (by simp)
  | b :: bits, s, i, 0, _, m, hm => by
    simp only [Tile.Construction.Passes.Lift.Lft1Shear.stationRun]
    exact List.mem_append_left _ (by simpa [liftAt, bitRun] using hm)
  | b :: bits, s, i, c + 1, hc, m, hm => by
    simp only [Tile.Construction.Passes.Lift.Lft1Shear.stationRun]
    refine List.mem_append_right _ ?_
    have hc' : c < bits.length := by simpa using hc
    refine stationRun_mem p bits (Tile.Construction.Passes.Lift.Lft1Control.step s b) (i + 1) c hc'
        m ?_
    have e1 : liftAt s (b :: bits) (c + 1) = liftAt (Tile.Construction.Passes.Lift.Lft1Control.step
        s b) bits c := by
      simp only [liftAt, List.take_succ_cons, bitRun]
      rfl
    have e2 : i + (c + 1) = i + 1 + c := by omega
    rw [e1, e2] at hm
    simpa using hm

/-- A station cell placed at column `c`. -/
theorem stationAt_cell (p : Tile.Construction.Passes.Delay.Control.Parity)
    (s : Tile.Construction.Passes.Lift.Lft1Control.State)
    (b : Bool) (i : Nat) (q : Position 3)
    (hq : q ∈ (Tile.Construction.Passes.Lift.Lft1Station.stationPiece p s b).map Prod.fst) :
    ∃ m ∈ Tile.Construction.Passes.Lift.Lft1Shear.stationAt p s b i, m.1 =
        pos (q 0 + 32 * (i : Int)) (q 1) (q 2) := by
  obtain ⟨⟨q', t⟩, hm, rfl⟩ := List.mem_map.mp hq
  exact ⟨_, List.mem_map.mpr ⟨(q', t), hm, rfl⟩, rfl⟩

/-- The store-cell height of a written bit, north-shifted: `17` for `true`, `19` for `false`. -/
theorem store_height (w : Bool) :
    Tile.Construction.Passes.Delay.Store.sourceStoreY w + 1 = if w then 17 else 19 := by
  cases w <;> simp [Tile.Construction.Passes.Delay.Store.sourceStoreY]

/-- The LIFT₁ handoff keeps the output word and shifts by `(0,17,7)`. -/
theorem lift_target (gate : Occurrence) (word : WordVersion)
    (p : Tile.Construction.Passes.Delay.Control.Parity)
    (key : Tile.Construction.Passes.Lift.Lft1Route.RouteKey)
    (live : Tile.Construction.Passes.Lift.Lft1Shear.finalRouteKey
        (Engine.finalState .lift1 word.bits) = some key)
    (piece : gate.source = .lift1 word p key live)
    (context : RunContext) (frame : NativeFrame)
    (target : gate.source.handoff gate.frame = some (.outgoing context frame)) :
    context.word.bits = Engine.output .lift1 word.bits ∧ frame = gate.frame.shift (pos 0 17 7) := by
  rw [piece] at target
  simp only [SourcePiece.handoff, Option.some.injEq, HandoffTarget.outgoing.injEq] at target
  obtain ⟨rfl, rfl⟩ := target
  exact ⟨rfl, rfl⟩

/-- The literal LIFT₁ cells of the next strip. -/
theorem lift_cells (p : Tile.Construction.Passes.Delay.Control.Parity)
    (key : Tile.Construction.Passes.Lift.Lft1Route.RouteKey)
    (bits : List Bool) (turn : Fin 4) :
    let P := ((Tile.Construction.Passes.Lift.Lft1Shear.shearedPass p key bits).map fun m =>
        (m.1, plainTile turn m.2)).map
      Prod.fst
    (∀ (c : Nat) (hc : c < bits.length),
      pos (32 * (c : Int) + 2)
        (if Tile.Construction.Passes.Lift.Lft1Control.written
            (liftAt Tile.Construction.Passes.Lift.Lft1Control.initial bits c) (bits[c]'hc)
          then 17 else 19)
        7 ∈ P) ∧
    (∀ c, c < bits.length →
      pos (32 * (c : Int) + 31) (if decide (c + 1 = bits.length) then 18 else 19)
        ((if decide (c + 1 = bits.length) then 1 else 0) + 7) ∈ P) ∧
    pos (-1) 25 11 ∈ P := by
  intro P
  have hP : P = (Tile.Construction.Passes.Lift.Lft1Shear.shearMoves
      (Tile.Construction.Passes.Lift.Lft1Shear.orderedPass p key bits)).map
      Prod.fst := by
    simp only
        [P, List.map_map, Function.comp_def, Tile.Construction.Passes.Lift.Lft1Shear.shearedPass]
  rw [hP]
  refine ⟨?_, ?_, ?_⟩
  · intro c hc
    obtain ⟨m, hm, hm1⟩ :=
        stationAt_cell p (liftAt Tile.Construction.Passes.Lift.Lft1Control.initial bits c)
      (bits[c]'hc) c _ (store_cell_mem p _ (bits[c]'hc))
    have hrun := stationRun_mem p bits Tile.Construction.Passes.Lift.Lft1Control.initial 0 c hc m
        (by
      simpa using hm)
    have hsh := shifted_mem_shearMoves (Tile.Construction.Passes.Lift.Lft1Shear.orderedPass p key
        bits) m
      (by unfold Tile.Construction.Passes.Lift.Lft1Shear.orderedPass; exact List.mem_append_left _
              hrun)
    rw [shifted_high m (by rw [hm1]; simp [pos]; cases
                            Tile.Construction.Passes.Lift.Lft1Control.written _ _ <;>
      simp [Tile.Construction.Passes.Delay.Store.sourceStoreY])] at hsh
    convert hsh using 1
    rw [hm1]
    funext d
    fin_cases d <;> simp [pos, store_height] <;> ring
  · intro c hc
    have hroute := route_marker_mem p key bits.length c hc
    obtain ⟨m, hm, hm1⟩ := List.mem_map.mp hroute
    have hsh := shifted_mem_shearMoves (Tile.Construction.Passes.Lift.Lft1Shear.orderedPass p key
        bits) m
      (by unfold Tile.Construction.Passes.Lift.Lft1Shear.orderedPass; exact List.mem_append_right _
              hm)
    rw [shifted_high m (by rw [hm1]; simp only [pos]; split <;> simp)] at hsh
    convert hsh using 1
    rw [hm1]
    funext d
    fin_cases d <;> simp [pos]
  · have hroute := route_stop_mem p key bits.length
    obtain ⟨m, hm, hm1⟩ := List.mem_map.mp hroute
    have hsh := shifted_mem_shearMoves (Tile.Construction.Passes.Lift.Lft1Shear.orderedPass p key
        bits) m
      (by unfold Tile.Construction.Passes.Lift.Lft1Shear.orderedPass; exact List.mem_append_right _
              hm)
    rw [shifted_high m (by rw [hm1]; simp [pos])] at hsh
    convert hsh using 1
    rw [hm1]
    funext d
    fin_cases d <;> simp [pos]

/-- Every LIFT₁ output bit is the station's written bit at its actual control. -/
theorem lift_output_get (w : List Bool) (c : Nat) (hc : c < w.length) :
    (Engine.output .lift1 w)[c]'(by
        rw [Tile.Construction.Passes.Delay.Generation.output_length]; exact hc) =
      Tile.Construction.Passes.Lift.Lft1Control.written (liftAt
          Tile.Construction.Passes.Lift.Lft1Control.initial w c) w[c] := by
  have h := Tile.Construction.Travel.AdjacentConsistent.bitRun_output_get? (Engine.delta .lift1) w
    (Engine.initial .lift1) c
  change (Engine.output .lift1 w)[c]? =
    w[c]?.map (fun b => Tile.Construction.Passes.Lift.Lft1Control.written
        (liftAt Tile.Construction.Passes.Lift.Lft1Control.initial w c) b) at h
  have ho : c < (Engine.output .lift1 w).length := by
    rw [Tile.Construction.Passes.Delay.Generation.output_length]
    exact hc
  simpa only [List.getElem?_eq_getElem hc, List.getElem?_eq_getElem ho,
    Option.map_some, Option.some.injEq] using h

/-- Gate-frame local strip cells of a `(0,17,7)` handoff, in closed form. -/
theorem read_local (c : Nat) (b : Bool) (L : Nat) (hc : c < L) :
    pos 0 17 7 + Position.translate (columnOrigin L c)
        (Tile.Construction.Passes.Delay.Driver.readGuard b) =
      pos (32 * (c : Int) + 2) (if b then 17 else 19) 7 := by
  rw [Tile.Construction.Passes.Fup.Links.columnOrigin_eq hc]
  cases b <;> funext d <;> fin_cases d <;>
    simp [Tile.Construction.Passes.Delay.Driver.readGuard, Position.translate, pos] <;> ring

theorem exit_local (c : Nat) (L : Nat) (hc : c < L) :
    pos 0 17 7 + Position.translate (columnOrigin L c)
        (Tile.Construction.Passes.Delay.Driver.exitGuard (decide (c + 1 = L))) =
      pos (32 * (c : Int) + 31) (if decide (c + 1 = L) then 18 else 19)
        ((if decide (c + 1 = L) then 1 else 0) + 7) := by
  rw [Tile.Construction.Passes.Fup.Links.columnOrigin_eq hc]
  cases decide (c + 1 = L) <;> funext d <;> fin_cases d <;>
    simp [Tile.Construction.Passes.Delay.Driver.exitGuard, Position.translate, pos] <;> ring

theorem cap_local (L : Nat) (hL : 0 < L) :
    pos 0 17 7 + Position.translate (columnOrigin L (L - 1)) (pos 31 1 1) =
      pos (32 * ((L - 1 : Nat) : Int) + 31) (if decide (L - 1 + 1 = L) then 18 else 19)
        ((if decide (L - 1 + 1 = L) then 1 else 0) + 7) := by
  have hc : L - 1 < L := by omega
  have hd : decide (L - 1 + 1 = L) = true := by simp only [decide_eq_true_eq]; omega
  rw [Tile.Construction.Passes.Fup.Links.columnOrigin_eq hc, hd]
  funext d
  fin_cases d <;> simp [Position.translate, pos] <;> ring

theorem stop_local : pos 0 17 7 + pos (-1) 8 4 = pos (-1) 25 11 := by
  funext d
  fin_cases d <;> simp [pos]

/-- **(0,17,7) single-piece strip writers from closed-form cells.** -/
theorem shift7_strip_writers {raw : RawSkeleton history} {N : Nat} (T : Tower raw N)
    (p : history.NonseedOccurrence) (hp : history.rank p < N)
    (gate : Occurrence) (registered : (T.1 p hp).source = .outgoing gate)
    (hnot : NotOutStation gate.source)
    (last : gate.index.val + 1 = (gate.source.moves gate.frame.turn).length)
    (context : RunContext) (hL : 0 < context.word.bits.length)
    (cread : ∀ (c : Nat) (hc : c < context.word.bits.length),
      pos (32 * (c : Int) + 2) (if context.word.bits[c]'hc then 17 else 19) 7 ∈
        (gate.source.moves gate.frame.turn).map Prod.fst)
    (cexit : ∀ c, c < context.word.bits.length →
      pos (32 * (c : Int) + 31) (if decide (c + 1 = context.word.bits.length) then 18 else 19)
        ((if decide (c + 1 = context.word.bits.length) then 1 else 0) + 7) ∈
        (gate.source.moves gate.frame.turn).map Prod.fst)
    (cstop : pos (-1) 25 11 ∈ (gate.source.moves gate.frame.turn).map Prod.fst) :
    StripWriters T p hp gate context (gate.frame.shift (pos 0 17 7)) := by
  refine single_piece_strip_writers T p hp gate registered hnot last context (pos 0 17 7)
    ?_ ?_ ?_ ?_
  · intro c
    rw [read_local c.val _ _ c.isLt]
    simpa only [List.get_eq_getElem] using cread c.val c.isLt
  · intro c
    rw [exit_local c.val _ c.isLt]
    exact cexit c.val c.isLt
  · rw [cap_local _ hL]
    exact cexit _ (by omega)
  · rw [stop_local]
    exact cstop

/-- **LIFT₁ strip writers.** -/
theorem lift_strip_writers {raw : RawSkeleton history} {N : Nat} (T : Tower raw N)
    (p : history.NonseedOccurrence) (hp : history.rank p < N)
    (gate : Occurrence) (registered : (T.1 p hp).source = .outgoing gate)
    (word : WordVersion) (parity : Tile.Construction.Passes.Delay.Control.Parity)
    (key : Tile.Construction.Passes.Lift.Lft1Route.RouteKey)
    (live : Tile.Construction.Passes.Lift.Lft1Shear.finalRouteKey
        (Engine.finalState .lift1 word.bits) = some key)
    (piece : gate.source = .lift1 word parity key live)
    (last : gate.index.val + 1 = (gate.source.moves gate.frame.turn).length)
    (context : RunContext) (frame : NativeFrame)
    (target : gate.source.handoff gate.frame = some (.outgoing context frame)) :
    StripWriters T p hp gate context frame := by
  obtain ⟨hbits, rfl⟩ := lift_target gate word parity key live piece context frame target
  have nonempty : word.bits ≠ [] := by
    have h := gate.nonemptyWord
    rw [piece] at h
    exact h
  have hlen : context.word.bits.length = word.bits.length := by
    rw [hbits, Tile.Construction.Passes.Delay.Generation.output_length]
  obtain ⟨hread, hexit, hstop⟩ := lift_cells parity key word.bits gate.frame.turn
  have moves : (gate.source.moves gate.frame.turn).map Prod.fst =
      ((Tile.Construction.Passes.Lift.Lft1Shear.shearedPass parity key word.bits).map
        fun m => (m.1, plainTile gate.frame.turn m.2)).map Prod.fst := by
    rw [piece]; rfl
  refine shift7_strip_writers T p hp gate registered (by rw [piece]; trivial) last context
    (by rw [hlen]; exact List.length_pos_of_ne_nil nonempty) ?_ ?_ ?_
  · intro c hc
    have hc' : c < word.bits.length := hlen ▸ hc
    have hb : context.word.bits[c]'hc =
        Tile.Construction.Passes.Lift.Lft1Control.written (liftAt
            Tile.Construction.Passes.Lift.Lft1Control.initial word.bits c) word.bits[c] := by
      rw [← lift_output_get word.bits c hc']
      simp only [hbits]
    rw [hb, moves]
    exact hread c hc'
  · intro c hc
    rw [hlen, moves]
    exact hexit c (hlen ▸ hc)
  · rw [moves]
    exact hstop

theorem setLastLaunch_fst :
    ∀ (l : List Tile.Construction.Passes.Lift.Lft1Shear.Move) (launch : String),
      (Tile.Construction.Passes.Lift.CopyFamily.setLastLaunch l launch).map Prod.fst =
          l.map Prod.fst
  | [], _ => rfl
  | [_], _ => rfl
  | m :: m' :: rest, launch => by
    have ih := setLastLaunch_fst (m' :: rest) launch
    simp only [Tile.Construction.Passes.Lift.CopyFamily.setLastLaunch, List.map_cons] at ih ⊢
    rw [ih]

theorem mem_zipIdx_get (bits : List Bool) (c : Nat) (hc : c < bits.length) :
    (bits[c], c) ∈ bits.zipIdx := by
  apply List.mem_iff_getElem.mpr
  exact ⟨c, by simpa using hc, by simp⟩

/-- The COPY handoffs keep the word and shift by `(0,17,7)`. -/
theorem copy_target (gate : Occurrence) (word : WordVersion)
    (parity : Tile.Construction.Passes.Delay.Control.Parity)
    (pass : Fin 2) (mode : Bool) (piece : gate.source = .copy word parity pass mode)
    (context : RunContext) (frame : NativeFrame)
    (target : gate.source.handoff gate.frame = some (.outgoing context frame)) :
    context.word.bits = word.bits ∧ frame = gate.frame.shift (pos 0 17 7) := by
  rw [piece] at target
  simp only [SourcePiece.handoff] at target
  split at target
  · simp only [Option.some.injEq, HandoffTarget.outgoing.injEq] at target
    obtain ⟨rfl, rfl⟩ := target
    exact ⟨by simp only [WordVersion.write, SourcePiece.output,
      Tile.Construction.Passes.Out.OutgoingEnvelope.copy_output], rfl⟩
  · simp only [Option.some.injEq, HandoffTarget.outgoing.injEq] at target
    obtain ⟨rfl, rfl⟩ := target
    exact ⟨by simp only [WordVersion.write, SourcePiece.output,
      Tile.Construction.Passes.Out.OutgoingEnvelope.copy_output], rfl⟩

/-- The literal COPY cells of the next strip. -/
theorem copy_cells (p : Tile.Construction.Passes.Delay.Control.Parity)
    (j : Tile.Construction.Passes.Lift.CopyFamily.Pass) (mu : Bool)
    (bits : List Bool) (turn : Fin 4) :
    let P := ((Tile.Construction.Passes.Lift.CopyFamily.shearedPass p j mu bits).map fun m =>
        (m.1, plainTile turn m.2)).map
      Prod.fst
    (∀ (c : Nat) (hc : c < bits.length),
      pos (32 * (c : Int) + 2) (if bits[c]'hc then 17 else 19) 7 ∈ P) ∧
    (∀ c, c < bits.length →
      pos (32 * (c : Int) + 31) (if decide (c + 1 = bits.length) then 18 else 19)
        ((if decide (c + 1 = bits.length) then 1 else 0) + 7) ∈ P) ∧
    pos (-1) 25 11 ∈ P := by
  intro P
  have hP : P = (Tile.Construction.Passes.Lift.Lft1Shear.shearMoves
      (Tile.Construction.Passes.Lift.CopyFamily.orderedPass p j mu bits)).map
      Prod.fst := by
    simp only
        [P, List.map_map, Function.comp_def, Tile.Construction.Passes.Lift.CopyFamily.shearedPass]
  have route : ∀ q, q ∈ (Tile.Construction.Passes.Lift.Lft1Route.routePieceN p .D bits.length).map
      Prod.fst →
      ∃ m ∈ Tile.Construction.Passes.Lift.CopyFamily.orderedPass p j mu bits, m.1 = q := by
    intro q hq
    have hq' : q ∈ (Tile.Construction.Passes.Lift.CopyFamily.setLastLaunch
        ((Tile.Construction.Passes.Lift.Lft1Route.routePieceN p .D bits.length).map
          fun x => (x.1, Tile.Construction.Passes.Lift.CopyFamily.copyTile j mu x.2))
        (Tile.Construction.Passes.Lift.CopyFamily.nextLaunch p j mu)).map Prod.fst := by
      rw [setLastLaunch_fst]
      simpa only [List.map_map, Function.comp_def] using hq
    obtain ⟨m, hm, hm1⟩ := List.mem_map.mp hq'
    exact ⟨m, by unfold Tile.Construction.Passes.Lift.CopyFamily.orderedPass; exact
                    List.mem_append_right _ hm, hm1⟩
  rw [hP]
  refine ⟨?_, ?_, ?_⟩
  · intro c hc
    have hstore := store_cell_mem p Tile.Construction.Passes.Lift.CopyFamily.identityState
        (bits[c]'hc)
    rw [Tile.Construction.Passes.Lift.CopyFamily.identity_written] at hstore
    obtain ⟨⟨q, t⟩, hqt, hq⟩ := List.mem_map.mp hstore
    let m : Tile.Construction.Passes.Lift.Lft1Shear.Move :=
      (pos (q 0 + 32 * (c : Int)) (q 1) (q 2), Tile.Construction.Passes.Lift.CopyFamily.copyTile j
          mu t)
    have hm : m ∈ Tile.Construction.Passes.Lift.CopyFamily.orderedPass p j mu bits := by
      unfold Tile.Construction.Passes.Lift.CopyFamily.orderedPass
      refine List.mem_append_left _ (List.mem_flatMap.mpr
          ⟨(bits[c], c), mem_zipIdx_get bits c hc, ?_⟩)
      refine List.mem_map.mpr ⟨(q, Tile.Construction.Passes.Lift.CopyFamily.copyTile j mu t), ?_,
          rfl⟩
      unfold Tile.Construction.Passes.Lift.CopyFamily.copyStationPiece
      exact List.mem_map.mpr ⟨(q, t), hqt, rfl⟩
    have hq1 : q = pos 2 (Tile.Construction.Passes.Delay.Store.sourceStoreY (bits[c]'hc) + 1) 0 :=
        hq
    have hsh := shifted_mem_shearMoves _ m hm
    rw [shifted_high m (by simp only [m, hq1, pos]; cases bits[c] <;>
      simp [Tile.Construction.Passes.Delay.Store.sourceStoreY])] at hsh
    convert hsh using 1
    simp only [m, hq1]
    funext d
    fin_cases d <;> simp [pos, store_height] <;> ring
  · intro c hc
    obtain ⟨m, hm, hm1⟩ := route _ (route_marker_mem p .D bits.length c hc)
    have hsh := shifted_mem_shearMoves _ m hm
    rw [shifted_high m (by rw [hm1]; simp only [pos]; split <;> simp)] at hsh
    convert hsh using 1
    rw [hm1]
    funext d
    fin_cases d <;> simp [pos]
  · obtain ⟨m, hm, hm1⟩ := route _ (route_stop_mem p .D bits.length)
    have hsh := shifted_mem_shearMoves _ m hm
    rw [shifted_high m (by rw [hm1]; simp [pos])] at hsh
    convert hsh using 1
    rw [hm1]
    funext d
    fin_cases d <;> simp [pos]

/-- **COPY strip writers.** -/
theorem copy_strip_writers {raw : RawSkeleton history} {N : Nat} (T : Tower raw N)
    (p : history.NonseedOccurrence) (hp : history.rank p < N)
    (gate : Occurrence) (registered : (T.1 p hp).source = .outgoing gate)
    (word : WordVersion) (parity : Tile.Construction.Passes.Delay.Control.Parity) (pass : Fin 2)
        (mode : Bool)
    (piece : gate.source = .copy word parity pass mode)
    (last : gate.index.val + 1 = (gate.source.moves gate.frame.turn).length)
    (context : RunContext) (frame : NativeFrame)
    (target : gate.source.handoff gate.frame = some (.outgoing context frame)) :
    StripWriters T p hp gate context frame := by
  obtain ⟨hbits, rfl⟩ := copy_target gate word parity pass mode piece context frame target
  have nonempty : word.bits ≠ [] := by
    have h := gate.nonemptyWord
    rw [piece] at h
    exact h
  have hlen : context.word.bits.length = word.bits.length := by rw [hbits]
  obtain ⟨hread, hexit, hstop⟩ := copy_cells parity pass mode word.bits gate.frame.turn
  have moves : (gate.source.moves gate.frame.turn).map Prod.fst =
      ((Tile.Construction.Passes.Lift.CopyFamily.shearedPass parity pass mode word.bits).map
        fun m => (m.1, plainTile gate.frame.turn m.2)).map Prod.fst := by
    rw [piece]; rfl
  refine shift7_strip_writers T p hp gate registered (by rw [piece]; trivial) last context
    (by rw [hlen]; exact List.length_pos_of_ne_nil nonempty) ?_ ?_ ?_
  · intro c hc
    have hc' : c < word.bits.length := hlen ▸ hc
    have hb : context.word.bits[c]'hc = word.bits[c] := by simp only [hbits]
    rw [hb, moves]
    exact hread c hc'
  · intro c hc
    rw [hlen, moves]
    exact hexit c (hlen ▸ hc)
  · rw [moves]
    exact hstop

end Tile.Construction.Passes.Lift.CopyStripWriters



end

-- source: Tile.Construction.Travel.StripWriters
section

set_option autoImplicit false

namespace Tile.Construction.Travel.StripWriters

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Checker.TreeStock (pos)

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

open Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

open Tile.Construction.Passes.Cbp.MaterialStep

open Tile.Construction.Passes.Out.OutgoingPassWriters

open Tile.Construction.Passes.Out.OutgoingStationChain

open Tile.Construction.Passes.Out.OutgoingStripCover

open Tile.Construction.Passes.Tdn.StripWriters

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

/-- **Strip writers from cell writers.** -/
theorem strip_writers_of_cells {raw : RawSkeleton history} {N : Nat} (T : Tower raw N)
    (p : history.NonseedOccurrence) (hp : history.rank p < N)
    (gate : Occurrence) (context : RunContext) (v : Position 3) (W : Position 3 → Prop)
    (hW : ∀ q, W q →
      ∃ (a : history.NonseedOccurrence) (ha : history.rank a ≤ history.rank p) (w : Occurrence),
        (T.1 a (lt_of_le_of_lt ha hp)).source = .outgoing w ∧
        w.source.context = gate.source.context ∧ w.frame = gate.frame ∧
        w.position = gate.frame.place q)
    (hread : ∀ c : Fin context.word.bits.length,
      W (v + Position.translate (columnOrigin context.word.bits.length c.val)
        (Tile.Construction.Passes.Delay.Driver.readGuard (context.word.bits.get c))))
    (hexit : ∀ c : Fin context.word.bits.length,
      W (v + Position.translate (columnOrigin context.word.bits.length c.val)
        (Tile.Construction.Passes.Delay.Driver.exitGuard (decide
            (c.val + 1 = context.word.bits.length)))))
    (hcap : W (v + Position.translate
        (columnOrigin context.word.bits.length (context.word.bits.length - 1)) (pos 31 1 1)))
    (hstop : W (v + pos (-1) 8 4)) :
    StripWriters T p hp gate context (gate.frame.shift v) := by
  intro need member notParent
  have site : ∀ local_, W (v + local_) → need.position = (gate.frame.shift v).place local_ →
      ∃ (a : history.NonseedOccurrence) (ha : history.rank a ≤ history.rank p)
          (writer : Occurrence),
        (T.1 a (lt_of_le_of_lt ha hp)).source = .outgoing writer ∧
        writer.source.context = gate.source.context ∧ writer.frame = gate.frame ∧
        writer.position = need.position := by
    intro local_ hq hneed
    obtain ⟨a, ha, w, hw, ws, wf, wpos⟩ := hW _ hq
    exact
        ⟨a, ha, w, hw, ws,
        wf, by rw [wpos, hneed, Tile.Construction.Tower.PredSeams.frame_shift_place]⟩
  rcases strip_cases context.word _ member with ⟨column, hr | he⟩ | hc | hs | hpar
  · exact site _ (hread column) (by rw [hr])
  · exact site _ (hexit column) (by rw [he])
  · exact site _ hcap (by rw [hc])
  · exact site _ hstop (by rw [hs])
  · subst hpar
    exact (notParent rfl).elim

/-- Every TRAVEL station places its north-shifted store cell. -/
theorem store_cell_mem (p : Tile.Construction.Passes.Delay.Control.Parity)
    (s : Tile.Construction.Travel.TrvControl.State)
    (b : Bool) :
    pos 2 (Tile.Construction.Passes.Delay.Store.sourceStoreY
        (Tile.Construction.Travel.TrvControl.written s b) + 1) 0 ∈
      (Tile.Construction.Travel.TrvStation.stationPiece p s b).map Prod.fst := by
  have raw : pos 2 (Tile.Construction.Passes.Delay.Store.sourceStoreY
      (Tile.Construction.Travel.TrvControl.written s b)) 0 ∈
      (Tile.Construction.Travel.TrvStore.rawStorePiece p s b).map Prod.fst := by
    cases p <;> simp [Tile.Construction.Travel.TrvStore.rawStorePiece,
        Tile.Construction.Travel.TrvStore.evenTerminal,
      Tile.Construction.Travel.TrvStore.oddTerminal]
  obtain ⟨⟨q, t⟩, hm, hq⟩ := List.mem_map.mp raw
  have native : Tile.Construction.Travel.TrvStation.northShift
      (Tile.Construction.Passes.Delay.Store.sourceStoreY
          (Tile.Construction.Travel.TrvControl.written s b)) q ∈
      (Tile.Construction.Travel.TrvStation.nativeStorePiece p s b).map Prod.fst := by
    unfold Tile.Construction.Travel.TrvStation.nativeStorePiece
    rw [List.map_flatMap]
    refine List.mem_flatMap.mpr ⟨(q, t), hm, ?_⟩
    dsimp only
    split_ifs <;> simp
  have e : Tile.Construction.Travel.TrvStation.northShift
      (Tile.Construction.Passes.Delay.Store.sourceStoreY
          (Tile.Construction.Travel.TrvControl.written s b)) q =
      pos 2 (Tile.Construction.Passes.Delay.Store.sourceStoreY
          (Tile.Construction.Travel.TrvControl.written s b) + 1) 0 := by
    dsimp only at hq
    subst hq
    funext d
    fin_cases d <;> simp [Tile.Construction.Travel.TrvStation.northShift, pos]
  rw [e] at native
  unfold Tile.Construction.Travel.TrvStation.stationPiece
      Tile.Construction.Travel.TrvStation.nativeStationPiece
  simp only [List.map_append, List.mem_append]
  left; left; left; right
  exact native

theorem lower_middle_marker :
    ((0, 19, 0) : Tile.Construction.Passes.Out.BtermLiftJ.Pt) ∈
        (Tile.Construction.Passes.Out.BtermLiftJ.lowerPiece .middle).map Prod.fst := by
  have h : ((Tile.Construction.Passes.Out.BtermLiftJ.lowerPiece .middle).map Prod.fst)[27]? =
      some (0, 19, 0) := by rfl
  exact List.mem_of_getElem? h

theorem lower_first_marker :
    ((0, 18, 1) : Tile.Construction.Passes.Out.BtermLiftJ.Pt) ∈
        (Tile.Construction.Passes.Out.BtermLiftJ.lowerPiece .first).map Prod.fst := by
  have h : ((Tile.Construction.Passes.Out.BtermLiftJ.lowerPiece .first).map Prod.fst)[25]? =
      some (0, 18, 1) := by rfl
  exact List.mem_of_getElem? h

theorem head_stop :
    ((0, 25, 4) : Tile.Construction.Passes.Out.BtermLiftJ.Pt) ∈
        Tile.Construction.Passes.Out.BtermLiftJ.headPiece.map Prod.fst := by
  have h : (Tile.Construction.Passes.Out.BtermLiftJ.headPiece.map Prod.fst)[33]? =
      some (0, 25, 4) := by rfl
  exact List.mem_of_getElem? h

theorem segsM_mem : ∀ (m k : Nat), 1 ≤ k → k ≤ m →
    ∀ x ∈ Tile.Construction.Passes.Out.BtermLiftJ.segPiece .middle,
      Tile.Construction.Passes.Out.BtermLiftJ.toMove (Tile.Construction.Passes.Out.BtermLiftJ.sh k)
          x ∈ Tile.Construction.Passes.Out.BtermLiftJ.segsM m
  | 0, k, h1, h2, _, _ => absurd h2 (by omega)
  | m + 1, k, h1, h2, x, hx => by
    simp only [Tile.Construction.Passes.Out.BtermLiftJ.segsM]
    by_cases hk : k = m + 1
    · subst hk
      exact List.mem_append_left _ (List.mem_map.mpr ⟨x, hx, rfl⟩)
    · exact List.mem_append_right _ (segsM_mem m k h1 (by omega) x hx)

/-- The keyed return body carries the lower marker of every segment and the head stop. -/
theorem bodyM_cells (m : Nat) :
    (∀ c, c ≤ m →
      Tile.Construction.Passes.Out.BtermLiftJ.P ((if decide (c + 1 = m + 1) then ((0, 18, 1) : Tile.Construction.Passes.Out.BtermLiftJ.Pt)
        else (0, 19, 0)) + Tile.Construction.Passes.Out.BtermLiftJ.sh (c + 1)) ∈
        (Tile.Construction.Passes.Out.BtermLiftJ.bodyM m).map Prod.fst) ∧
    Tile.Construction.Passes.Out.BtermLiftJ.P ((0, 25, 4) +
        Tile.Construction.Passes.Out.BtermLiftJ.sh 0) ∈
        (Tile.Construction.Passes.Out.BtermLiftJ.bodyM m).map Prod.fst := by
  refine ⟨?_, ?_⟩
  · intro c hc
    by_cases final : c + 1 = m + 1
    · have hcm : c = m := by omega
      subst hcm
      simp only [final, decide_true, if_true]
      obtain ⟨x, hx, hx1⟩ := List.mem_map.mp lower_first_marker
      unfold Tile.Construction.Passes.Out.BtermLiftJ.bodyM
      simp only [List.map_append, List.map_map, Function.comp_def]
      refine List.mem_append_right _ (List.mem_append_left _ (List.mem_map.mpr ⟨x, ?_, ?_⟩))
      · exact List.mem_append_left _ (List.mem_append_left _ hx)
      · simp only [Tile.Construction.Passes.Out.BtermLiftJ.toMove, hx1]
    · simp only [final, decide_false]
      simp only [Bool.false_eq_true, if_false]
      obtain ⟨x, hx, hx1⟩ := List.mem_map.mp lower_middle_marker
      have hseg := segsM_mem m (c + 1) (by omega) (by omega) x
        (List.mem_append_left _ (List.mem_append_left _ hx))
      unfold Tile.Construction.Passes.Out.BtermLiftJ.bodyM
      simp only [List.map_append]
      refine List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ ?_))
      refine List.mem_map.mpr ⟨_, hseg, ?_⟩
      simp only [Tile.Construction.Passes.Out.BtermLiftJ.toMove, hx1]
  · obtain ⟨x, hx, hx1⟩ := List.mem_map.mp head_stop
    unfold Tile.Construction.Passes.Out.BtermLiftJ.bodyM
    simp only [List.map_append, List.map_map, Function.comp_def]
    refine List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
      (List.mem_map.mpr ⟨x, hx, ?_⟩)))
    simp only [Tile.Construction.Passes.Out.BtermLiftJ.toMove, hx1]

/-- The TRAVEL route positions contain the keyed return body positions. -/
theorem travel_route_mem (word : WordVersion) (p : Tile.Construction.Passes.Delay.Control.Parity)
    (mode : Tile.Construction.Travel.TrvKey.Mode) (key : Tile.Construction.Travel.TrvKey.Key)
    (live : Tile.Construction.Travel.TrvControl.finalKey
        (Engine.finalState (.travel mode) word.bits) = some (.live key))
    (turn : Fin 4) (q : Position 3)
    (hq : q ∈ (Tile.Construction.Passes.Out.BtermLiftJ.bodyM (word.bits.length - 1)).map Prod.fst) :
    q ∈ ((SourcePiece.travelRoute word p mode key live).moves turn).map Prod.fst := by
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hq
  simp only [SourcePiece.moves, Tile.Construction.Travel.J.trvRoute,
      Tile.Construction.Travel.J.outRouteRL, List.map_map,
    List.map_cons, Function.comp_def]
  refine List.mem_cons_of_mem _ (List.mem_map.mpr ⟨m, hm, ?_⟩)
  rfl

/-- A `(0,17,0)` read guard is the north-shifted store cell of its written bit. -/
theorem read_cell_eq (L c : Nat) (hc : c < L) (w : Bool) :
    Position.translate (columnOrigin L c) (pos 2 (Tile.Construction.Passes.Delay.Store.sourceStoreY
        w + 1) 0) =
      pos 0 17 0 + Position.translate (columnOrigin L c)
          (Tile.Construction.Passes.Delay.Driver.readGuard w) := by
  rw [Tile.Construction.Passes.Fup.Links.columnOrigin_eq hc]
  cases w <;> funext d <;> fin_cases d <;>
    simp [Tile.Construction.Passes.Delay.Driver.readGuard,
        Tile.Construction.Passes.Delay.Store.sourceStoreY,
      Position.translate, pos] <;> ring

theorem travel_target (gate : Occurrence) (word : WordVersion)
    (p : Tile.Construction.Passes.Delay.Control.Parity)
    (mode : Tile.Construction.Travel.TrvKey.Mode) (key : Tile.Construction.Travel.TrvKey.Key)
    (live : Tile.Construction.Travel.TrvControl.finalKey
        (Engine.finalState (.travel mode) word.bits) = some (.live key))
    (piece : gate.source = .travelRoute word p mode key live)
    (context : RunContext) (frame : NativeFrame)
    (target : gate.source.handoff gate.frame = some (.outgoing context frame)) :
    context.word.bits = Engine.output (.travel mode) word.bits ∧
      frame = gate.frame.shift (pos 0 17 0) := by
  rw [piece] at target
  simp only [SourcePiece.handoff, travelReceiver, Option.some.injEq] at target
  split at target <;>
    · simp only [Option.some.injEq, HandoffTarget.outgoing.injEq] at target
      obtain ⟨rfl, rfl⟩ := target
      exact ⟨by simp only [WordVersion.write, SourcePiece.output, DelayRun.word,
        Tile.Construction.Passes.Delay.Word.stageRow], rfl⟩

/-- **TRAVEL strip writers.** -/
theorem travel_strip_writers {raw : RawSkeleton history} {N : Nat} (T : Tower raw N)
    (p : history.NonseedOccurrence) (hp : history.rank p < N)
    (gate : Occurrence) (registered : (T.1 p hp).source = .outgoing gate)
    (word : WordVersion) (parity : Tile.Construction.Passes.Delay.Control.Parity)
    (mode : Tile.Construction.Travel.TrvKey.Mode) (key : Tile.Construction.Travel.TrvKey.Key)
    (live : Tile.Construction.Travel.TrvControl.finalKey
        (Engine.finalState (.travel mode) word.bits) = some (.live key))
    (piece : gate.source = .travelRoute word parity mode key live)
    (last : gate.index.val + 1 = (gate.source.moves gate.frame.turn).length)
    (context : RunContext) (frame : NativeFrame)
    (target : gate.source.handoff gate.frame = some (.outgoing context frame)) :
    StripWriters T p hp gate context frame := by
  obtain ⟨hbits, rfl⟩ := travel_target gate word parity mode key live piece context frame target
  have hnot : NotOutStation gate.source := by rw [piece]; trivial
  have nonempty : word.bits ≠ [] := by
    have h := gate.nonemptyWord
    rw [piece] at h
    exact h
  have hL : 0 < word.bits.length := List.length_pos_of_ne_nil nonempty
  have hlen : context.word.bits.length = word.bits.length := by
    rw [hbits, Tile.Construction.Passes.Delay.Generation.output_length]
  -- writers at route cells and at station read cells
  let W : Position 3 → Prop := fun q =>
    q ∈ (gate.source.moves gate.frame.turn).map Prod.fst ∨
    ∃ (c : Fin word.bits.length)
      (index : Fin ((SourcePiece.travelStation word parity mode c).moves gate.frame.turn).length),
      (((SourcePiece.travelStation word parity mode c).moves gate.frame.turn).get index).1 = q
  have hW : ∀ q, W q →
      ∃ (a : history.NonseedOccurrence) (ha : history.rank a ≤ history.rank p) (w : Occurrence),
        (T.1 a (lt_of_le_of_lt ha hp)).source = .outgoing w ∧
        w.source.context = gate.source.context ∧ w.frame = gate.frame ∧
        w.position = gate.frame.place q := by
    intro q hq
    rcases hq with hq | ⟨c, index, hindex⟩
    · exact route_site_writer T p hp gate registered hnot last q hq
    · obtain ⟨a, ha, w, hw, ws, wf, wi⟩ :=
        route_station_writer T (travelFamily (code := code) (hcode := hcode) (hseed := hseed)
          word parity mode) p hp gate registered hnot
          (fun r' hr' h => by simp only [IsEntry, hr', piece] at h)
          (fun b h => by
            rw [piece] at h
            cases h with
            | travelReset _ _ _ c column => exact ⟨c, column, rfl⟩)
          c index
      refine ⟨a, le_of_lt ha, w, hw, by rw [ws, piece]; rfl, wf, ?_⟩
      rw [writer_position w _ gate.frame index ws wf wi]
      change gate.frame.place (((SourcePiece.travelStation word parity mode c).moves
        gate.frame.turn).get index).1 = _
      rw [hindex]
  obtain ⟨hmarker, hstopCell⟩ := bodyM_cells (word.bits.length - 1)
  have hroute : ∀ q, q ∈ (Tile.Construction.Passes.Out.BtermLiftJ.bodyM (word.bits.length - 1)).map
      Prod.fst → W q := by
    intro q hq
    left
    rw [piece]
    exact travel_route_mem word parity mode key live gate.frame.turn q hq
  have exitCell : ∀ c : Nat, c < word.bits.length →
      pos 0 17 0 + Position.translate (columnOrigin word.bits.length c)
        (Tile.Construction.Passes.Delay.Driver.exitGuard (decide (c + 1 = word.bits.length))) =
      Tile.Construction.Passes.Out.BtermLiftJ.P ((if decide (c + 1 = word.bits.length - 1 + 1) then
        ((0, 18, 1) : Tile.Construction.Passes.Out.BtermLiftJ.Pt) else (0, 19, 0)) +
            Tile.Construction.Passes.Out.BtermLiftJ.sh (c + 1)) := by
    intro c hc
    have hd : decide (c + 1 = word.bits.length - 1 + 1) = decide (c + 1 = word.bits.length) := by
      congr 1; apply propext; omega
    rw [hd, Tile.Construction.Passes.Fup.Links.columnOrigin_eq hc]
    cases decide (c + 1 = word.bits.length) <;> funext d <;> fin_cases d <;>
      simp [Tile.Construction.Passes.Delay.Driver.exitGuard, Position.translate, pos,
          Tile.Construction.Passes.Out.BtermLiftJ.P,
        Tile.Construction.Passes.Out.BtermLiftJ.sh] <;> ring
  refine strip_writers_of_cells T p hp gate context (pos 0 17 0) W hW ?_ ?_ ?_ ?_
  · -- read: the station store cell
    intro column
    obtain ⟨cv, hcv⟩ : ∃ cv, column.val = cv := ⟨_, rfl⟩
    have hc : cv < word.bits.length := by rw [← hcv, ← hlen]; exact column.isLt
    have hb : context.word.bits.get column = Tile.Construction.Travel.TrvControl.written
        (Engine.stateAt (.travel mode) word.bits cv) (word.bits[cv]'hc) := by
      rw [← Tile.Construction.Travel.AdjacentConsistent.travel_output_get word.bits mode cv hc]
      have e := Tile.Construction.Tower.PredCell.get_congr_list hbits column
        ⟨cv, by rw [Tile.Construction.Passes.Delay.Generation.output_length]; exact hc⟩ hcv
      rw [e]
      rfl
    right
    have hstore := store_cell_mem parity (Engine.stateAt (.travel mode) word.bits cv)
      (word.bits[cv]'hc)
    obtain ⟨m, hm, hm1⟩ := List.mem_map.mp hstore
    have member : (Position.translate (columnOrigin word.bits.length cv) m.1,
        plainTile gate.frame.turn m.2) ∈
        (SourcePiece.travelStation word parity mode ⟨cv, hc⟩).moves gate.frame.turn := by
      simp only [SourcePiece.moves, shiftMoves, List.map_map, Function.comp_def]
      exact List.mem_map.mpr ⟨m, hm, rfl⟩
    obtain ⟨index, hindex⟩ := List.mem_iff_get.mp member
    refine ⟨⟨cv, hc⟩, index, ?_⟩
    rw [hindex, hm1, hb, hcv, hlen]
    exact read_cell_eq _ _ hc _
  · intro column
    obtain ⟨cv, hcv⟩ : ∃ cv, column.val = cv := ⟨_, rfl⟩
    have hc : cv < word.bits.length := by rw [← hcv, ← hlen]; exact column.isLt
    simp only [hcv, hlen]
    rw [exitCell cv hc]
    exact hroute _ (hmarker cv (by omega))
  · simp only [hlen]
    have hc : word.bits.length - 1 < word.bits.length := by omega
    have e : pos 0 17 0 + Position.translate (columnOrigin word.bits.length (word.bits.length - 1))
        (pos 31 1 1) = pos 0 17 0 + Position.translate
          (columnOrigin word.bits.length (word.bits.length - 1))
          (Tile.Construction.Passes.Delay.Driver.exitGuard (decide
              (word.bits.length - 1 + 1 = word.bits.length))) := by
      have hd : decide (word.bits.length - 1 + 1 = word.bits.length) = true := by
        simp only [decide_eq_true_eq]; omega
      rw [hd]; rfl
    rw [e, exitCell _ hc]
    exact hroute _ (hmarker _ (le_refl _))
  · have e : pos 0 17 0 + pos (-1) 8 4 = Tile.Construction.Passes.Out.BtermLiftJ.P
      ((0, 25, 4) + Tile.Construction.Passes.Out.BtermLiftJ.sh 0) := by
      funext d
      fin_cases d <;> simp [pos, Tile.Construction.Passes.Out.BtermLiftJ.P,
          Tile.Construction.Passes.Out.BtermLiftJ.sh]
    rw [e]
    exact hroute _ hstopCell

end Tile.Construction.Travel.StripWriters



end

-- source: Tile.Construction.Passes.Delay.StripWriters
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.StripWriters

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (pos)

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

open Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

open Tile.Construction.Passes.Cbp.MaterialStep

open Tile.Construction.Passes.Out.OutgoingPassWriters

open Tile.Construction.Passes.Out.OutgoingStationChain

open Tile.Construction.Passes.Out.OutgoingStripCover

open Tile.Construction.Passes.Tdn.StripWriters Tile.Construction.Travel.StripWriters

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

/-- Every DELAY station places its north-shifted store cell. -/
theorem store_cell_mem (μ : Tile.Construction.Passes.Delay.Control.Mode)
    (p : Tile.Construction.Passes.Delay.Control.Parity)
    (s : Tile.Construction.Passes.Delay.Control.DState) (b : Bool) :
    pos 2 (Tile.Construction.Passes.Delay.Store.sourceStoreY
        (Tile.Construction.Passes.Delay.Control.delta s b).1 + 1) 0 ∈
      (Tile.Construction.Passes.Delay.Station.stationPiece μ p s b).map Prod.fst := by
  have raw : pos 2 (Tile.Construction.Passes.Delay.Store.sourceStoreY
      (Tile.Construction.Passes.Delay.Control.delta s b).1) 0 ∈
      (Tile.Construction.Passes.Delay.Store.rawStorePiece μ p s b).map Prod.fst := by
    cases p <;> simp [Tile.Construction.Passes.Delay.Store.rawStorePiece,
        Tile.Construction.Passes.Delay.Store.evenTerminal,
      Tile.Construction.Passes.Delay.Store.oddTerminal]
  obtain ⟨⟨q, t⟩, hm, hq⟩ := List.mem_map.mp raw
  have native : Tile.Construction.Passes.Delay.Station.northShift
      (Tile.Construction.Passes.Delay.Store.sourceStoreY
          (Tile.Construction.Passes.Delay.Control.delta s b).1) q ∈
      (Tile.Construction.Passes.Delay.Station.nativeStorePiece μ p s b).map Prod.fst := by
    unfold Tile.Construction.Passes.Delay.Station.nativeStorePiece
    rw [List.map_flatMap]
    refine List.mem_flatMap.mpr ⟨(q, t), hm, ?_⟩
    dsimp only
    split_ifs <;> simp
  have e : Tile.Construction.Passes.Delay.Station.northShift
      (Tile.Construction.Passes.Delay.Store.sourceStoreY
          (Tile.Construction.Passes.Delay.Control.delta s b).1) q =
      pos 2 (Tile.Construction.Passes.Delay.Store.sourceStoreY
          (Tile.Construction.Passes.Delay.Control.delta s b).1 + 1) 0 := by
    dsimp only at hq
    subst hq
    funext d
    fin_cases d <;> simp [Tile.Construction.Passes.Delay.Station.northShift, pos]
  rw [e] at native
  unfold Tile.Construction.Passes.Delay.Station.stationPiece
      Tile.Construction.Passes.Delay.Station.nativeStationPiece
  simp only [List.map_append, List.mem_append]
  left; left; left; right
  exact native

/-- A point of an indexed polyline piece is a cell of that piece. -/
theorem indexed_mem {L : Type} (pts : List Tile.Construction.Passes.Fan.StructuralGuide.Pt)
    (tile : Fin pts.length → PhysicalTile 3 L) (q : Tile.Construction.Passes.Fan.StructuralGuide.Pt)
        (hq : q ∈ pts) :
    pos q.1 q.2.1 q.2.2 ∈ ((List.finRange pts.length).map fun i =>
      let r := Tile.Construction.Passes.Delay.StructuralRoutePrefix.point pts i
      (pos r.1 r.2.1 r.2.2, tile i)).map Prod.fst := by
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hq
  simp only [List.map_map, Function.comp_def]
  exact List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩

/-- The continuation after its prefix carries every segment marker and the head stop. -/
theorem continuation_cells (μ : Tile.Construction.Passes.Delay.Control.Mode)
    (p : Tile.Construction.Passes.Delay.Control.Parity)
    (k : Tile.Construction.Passes.Delay.Control.DKey) (n : Nat) :
    let xs := (Tile.Construction.Passes.Delay.StructuralRouteContinuation.continuingPiece μ p k 0 0
        n).drop
      (Tile.Construction.Passes.Delay.StructuralRouteGeometry.prefixPoints (32 * (n : Int) - 1) 0
          k).length
    (∀ c, c < n →
      pos (32 * (c : Int) + 31) (if decide (c + 1 = n) then 18 else 19)
        (if decide (c + 1 = n) then 1 else 0) ∈ xs.map Prod.fst) ∧
    pos (-1) 25 4 ∈ xs.map Prod.fst := by
  intro xs
  have hx : (0 : Int) - 1 + 32 * (n : Int) = 32 * (n : Int) - 1 := by ring
  have hxs : xs = [(pos (32 * (n : Int) - 1) (0 + 8) 5,
        Tile.Construction.Passes.Delay.StructuralRouteContinuation.tailForkTile μ p k)] ++
      ((List.range n).reverse.flatMap fun i =>
        Tile.Construction.Passes.Delay.StructuralRouteContinuation.segmentPiece μ p k
            (decide (i + 1 = n))
          (0 - 1 + 32 * ((i + 1 : Nat) : Int)) 0) ++
      Tile.Construction.Passes.Delay.StructuralRouteContinuation.headPiece μ p k
        (Tile.Construction.Passes.Delay.StructuralRouteContinuation.nextLaunch μ p k) (0 - 1)
            0 := by
    simp only [xs, Tile.Construction.Passes.Delay.StructuralRouteContinuation.continuingPiece, hx,
        List.append_assoc]
    rw [List.drop_left']
    simp [Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixPiece]
  rw [hxs]
  refine ⟨?_, ?_⟩
  · intro c hc
    simp only [List.map_append, List.mem_append]
    left; right
    rw [List.map_flatMap]
    refine List.mem_flatMap.mpr ⟨c, by simpa using hc, ?_⟩
    unfold Tile.Construction.Passes.Delay.StructuralRouteContinuation.segmentPiece
        Tile.Construction.Passes.Delay.StructuralRouteContinuation.lowerPiece
    simp only [List.map_append, List.mem_append]
    left; left
    have h := Tile.Construction.Passes.Lift.PassCells.lower_marker_mem
        (0 - 1 + 32 * ((c + 1 : Nat) : Int)) 0
      (decide (c + 1 = n))
    have e : pos (32 * (c : Int) + 31) (if decide (c + 1 = n) then 18 else 19)
        (if decide (c + 1 = n) then 1 else 0) =
        pos (0 - 1 + 32 * ((c + 1 : Nat) : Int)) (0 + if decide (c + 1 = n) then 18 else 19)
          (if decide (c + 1 = n) then 1 else 0) := by
      funext d
      fin_cases d <;> simp [pos] <;> push_cast <;> ring
    rw [e]
    exact indexed_mem _ _ _ h
  · simp only [List.map_append, List.mem_append]
    right
    have h := Tile.Construction.Passes.Lift.PassCells.head_stop_mem (0 - 1) 0
    have e : pos (-1) 25 4 = pos (0 - 1) (0 + 25) 4 := by simp
    rw [e]
    unfold Tile.Construction.Passes.Delay.StructuralRouteContinuation.headPiece
    exact indexed_mem _ _ _ h

theorem next_bits (run : DelayRun) :
    run.next.word.bits = Engine.output (.delay run.initial) run.word.bits := by
  show Tile.Construction.Passes.Delay.Word.stageRow run.original.bits (run.generation + 1) =
    (bitRun Tile.Construction.Passes.Delay.Control.delta run.initial run.word.bits).1
  rw [Tile.Construction.Passes.Delay.Generation.bitRun_delay_eq]
  rfl

theorem delay_output_get (init : Tile.Construction.Passes.Delay.Control.DState) (w : List Bool)
    (c : Nat)
    (hc : c < w.length) :
    (Engine.output (.delay init) w)[c]'(by
        rw [Tile.Construction.Passes.Delay.Generation.output_length]; exact hc) =
      (Tile.Construction.Passes.Delay.Control.delta (Engine.stateAt (.delay init) w c) w[c]).1 := by
  have h := Tile.Construction.Travel.AdjacentConsistent.bitRun_output_get?
      (Engine.delta (.delay init)) w
    (Engine.initial (.delay init)) c
  change (Engine.output (.delay init) w)[c]? =
    w[c]?.map (fun b => (Tile.Construction.Passes.Delay.Control.delta
                            (Engine.stateAt (.delay init) w c) b).1) at h
  have ho : c < (Engine.output (.delay init) w).length := by
    rw [Tile.Construction.Passes.Delay.Generation.output_length]
    exact hc
  simpa only [List.getElem?_eq_getElem hc, List.getElem?_eq_getElem ho,
    Option.map_some, Option.some.injEq] using h

theorem gate_frame (gate : Occurrence) (run : DelayRun)
    (hkind : gate.source.context.kind = .delay run) : gate.frame = run.frame := by
  have h := gate.frame_eq
  unfold SourcePiece.FrameCompatible at h
  rw [hkind] at h
  exact h

/-- Gate-frame local cells of a `(0,17,0)` handoff, in closed form. -/
theorem exit_local0 (c L : Nat) (hc : c < L) :
    pos 0 17 0 + Position.translate (columnOrigin L c)
        (Tile.Construction.Passes.Delay.Driver.exitGuard (decide (c + 1 = L))) =
      pos (32 * (c : Int) + 31) (if decide (c + 1 = L) then 18 else 19)
        (if decide (c + 1 = L) then 1 else 0) := by
  rw [Tile.Construction.Passes.Fup.Links.columnOrigin_eq hc]
  cases decide (c + 1 = L) <;> funext d <;> fin_cases d <;>
    simp [Tile.Construction.Passes.Delay.Driver.exitGuard, Position.translate, pos] <;> ring

theorem cap_local0 (L : Nat) (hL : 0 < L) :
    pos 0 17 0 + Position.translate (columnOrigin L (L - 1)) (pos 31 1 1) =
      pos 0 17 0 + Position.translate (columnOrigin L (L - 1))
        (Tile.Construction.Passes.Delay.Driver.exitGuard (decide (L - 1 + 1 = L))) := by
  have hd : decide (L - 1 + 1 = L) = true := by simp only [decide_eq_true_eq]; omega
  rw [hd]; rfl

/-- **Generation strip writers**, from an actual registered piece `r` of the generation (the gate
or the repaired `delayNew`) entered from the completed last station, and route cells of the gate. -/
theorem generation_strip_writers {raw : RawSkeleton history} {N : Nat} (T : Tower raw N)
    (p : history.NonseedOccurrence) (hp : history.rank p < N)
    (gate : Occurrence) (registered : (T.1 p hp).source = .outgoing gate)
    (hnot : NotOutStation gate.source)
    (last : gate.index.val + 1 = (gate.source.moves gate.frame.turn).length)
    (run : DelayRun) (hctx : gate.source.context = ⟨run.word, .delay run⟩)
    (a0 : history.NonseedOccurrence) (ha0 : history.rank a0 ≤ history.rank p) (r : Occurrence)
    (hr : (T.1 a0 (lt_of_le_of_lt ha0 hp)).source = .outgoing r) (rframe : r.frame = gate.frame)
    (rnot : NotOutStation r.source)
    (rentry : ∀ r' : Occurrence, r'.source = r.source →
      ¬ IsEntry (code := code) (hcode := hcode) (hseed := hseed) (.outgoing r'))
    (rjoin : ∀ b : SourcePiece, PieceJoin b r.source →
      ∃ c : Fin run.word.bits.length, c.val + 1 = run.word.bits.length ∧ b = .delayStation run c)
    (rctx : r.source.context = gate.source.context)
    (cells : (∀ c, c < run.word.bits.length →
      pos (32 * (c : Int) + 31) (if decide (c + 1 = run.word.bits.length) then 18 else 19)
        (if decide (c + 1 = run.word.bits.length) then 1 else 0) ∈
          (gate.source.moves gate.frame.turn).map Prod.fst) ∧
      pos (-1) 25 4 ∈ (gate.source.moves gate.frame.turn).map Prod.fst) :
    StripWriters T p hp gate ⟨run.next.word, .delay run.next⟩ (gate.frame.shift (pos 0 17 0)) := by
  have nonempty : run.word.bits ≠ [] := by
    have h := gate.nonemptyWord
    rw [hctx] at h
    exact h
  have hL : 0 < run.word.bits.length := List.length_pos_of_ne_nil nonempty
  have hbits := next_bits run
  have hlen : run.next.word.bits.length = run.word.bits.length := by
    rw [hbits, Tile.Construction.Passes.Delay.Generation.output_length]
  let W : Position 3 → Prop := fun q =>
    q ∈ (gate.source.moves gate.frame.turn).map Prod.fst ∨
    ∃ (c : Fin run.word.bits.length)
      (index : Fin ((SourcePiece.delayStation run c).moves gate.frame.turn).length),
      (((SourcePiece.delayStation run c).moves gate.frame.turn).get index).1 = q
  have hW : ∀ q, W q →
      ∃ (a : history.NonseedOccurrence) (ha : history.rank a ≤ history.rank p) (w : Occurrence),
        (T.1 a (lt_of_le_of_lt ha hp)).source = .outgoing w ∧
        w.source.context = gate.source.context ∧ w.frame = gate.frame ∧
        w.position = gate.frame.place q := by
    intro q hq
    rcases hq with hq | ⟨c, index, hindex⟩
    · exact route_site_writer T p hp gate registered hnot last q hq
    · have index' : Fin ((SourcePiece.delayStation run c).moves r.frame.turn).length := by
        rw [rframe]; exact index
      obtain ⟨a, ha, w, hw, ws, wf, wi⟩ :=
        route_station_writer T (delayFamily (code := code) (hcode := hcode) (hseed := hseed) run)
          a0 (lt_of_le_of_lt ha0 hp) r hr rnot rentry rjoin c
              ⟨index.val, by rw [rframe]; exact index.isLt⟩
      refine ⟨a, le_trans (le_of_lt ha) ha0, w, hw, ?_, wf.trans rframe, ?_⟩
      · rw [ws, hctx]; rfl
      · rw [writer_position w _ gate.frame index ws (wf.trans rframe) wi]
        change gate.frame.place (((SourcePiece.delayStation run c).moves
          gate.frame.turn).get index).1 = _
        rw [hindex]
  obtain ⟨hmarker, hstopCell⟩ := cells
  refine strip_writers_of_cells T p hp gate _ (pos 0 17 0) W hW ?_ ?_ ?_ ?_
  · intro column
    obtain ⟨cv, hcv⟩ : ∃ cv, column.val = cv := ⟨_, rfl⟩
    have hc : cv < run.word.bits.length := by rw [← hcv, ← hlen]; exact column.isLt
    have hb : run.next.word.bits.get column = (Tile.Construction.Passes.Delay.Control.delta
        (Engine.stateAt (.delay run.initial) run.word.bits cv) (run.word.bits[cv]'hc)).1 := by
      rw [← delay_output_get run.initial run.word.bits cv hc]
      have e := Tile.Construction.Tower.PredCell.get_congr_list hbits column
        ⟨cv, by rw [Tile.Construction.Passes.Delay.Generation.output_length]; exact hc⟩ hcv
      rw [e]
      rfl
    right
    have hstore := store_cell_mem run.mode run.parity
      (Engine.stateAt (.delay run.initial) run.word.bits cv) (run.word.bits[cv]'hc)
    obtain ⟨m, hm, hm1⟩ := List.mem_map.mp hstore
    have member : (Position.translate (columnOrigin run.word.bits.length cv) m.1,
        delayTile gate.frame.turn m.2) ∈
        (SourcePiece.delayStation run ⟨cv, hc⟩).moves gate.frame.turn := by
      simp only [SourcePiece.moves]
      exact List.mem_map.mpr ⟨m, hm, rfl⟩
    obtain ⟨index, hindex⟩ := List.mem_iff_get.mp member
    refine ⟨⟨cv, hc⟩, index, ?_⟩
    simp only []
    rw [hindex, hm1, hb, hcv, hlen]
    exact read_cell_eq _ _ hc _
  · intro column
    obtain ⟨cv, hcv⟩ : ∃ cv, column.val = cv := ⟨_, rfl⟩
    have hc : cv < run.word.bits.length := by rw [← hcv, ← hlen]; exact column.isLt
    simp only [hcv, hlen]
    rw [exit_local0 cv _ hc]
    exact Or.inl (hmarker cv hc)
  · simp only [hlen]
    rw [cap_local0 _ hL, exit_local0 _ _ (by omega)]
    exact Or.inl (hmarker _ (by omega))
  · have e : pos 0 17 0 + pos (-1) 8 4 = pos (-1) 25 4 := by
      funext d
      fin_cases d <;> simp [pos]
    rw [e]
    exact Or.inl hstopCell

/-- The idle-route and continuing-tail handoffs are the next generation in `(0,17,0)`. -/
theorem generation_target (gate : Occurrence) (run : DelayRun)
    (hkind : gate.source.context.kind = .delay run)
    (context : RunContext) (frame : NativeFrame)
    (hnext : some (HandoffTarget.outgoing ⟨run.next.word, .delay run.next⟩ run.next.frame) =
      some (.outgoing context frame)) :
    context = ⟨run.next.word, .delay run.next⟩ ∧ frame = gate.frame.shift (pos 0 17 0) := by
  simp only [Option.some.injEq, HandoffTarget.outgoing.injEq] at hnext
  obtain ⟨rfl, rfl⟩ := hnext
  refine ⟨rfl, ?_⟩
  rw [gate_frame gate run hkind]
  exact Tile.Construction.Intake.HandoffEntryGeometry.delay_next_frame run

/-- **DELAY idle-route strip writers.** -/
theorem idle_strip_writers {raw : RawSkeleton history} {N : Nat} (T : Tower raw N)
    (p : history.NonseedOccurrence) (hp : history.rank p < N)
    (gate : Occurrence) (registered : (T.1 p hp).source = .outgoing gate)
    (run : DelayRun) (phase : Nat) (key : run.key = .idle phase)
    (piece : gate.source = .delayIdle run phase key)
    (last : gate.index.val + 1 = (gate.source.moves gate.frame.turn).length)
    (context : RunContext) (frame : NativeFrame)
    (target : gate.source.handoff gate.frame = some (.outgoing context frame)) :
    StripWriters T p hp gate context frame := by
  have hkind : gate.source.context.kind = .delay run := by rw [piece]; rfl
  have target' := target
  rw [piece] at target'
  simp only [SourcePiece.handoff] at target'
  obtain ⟨rfl, rfl⟩ := generation_target gate run hkind context frame target'
  have hnot : NotOutStation gate.source := by rw [piece]; trivial
  have hctx : gate.source.context = ⟨run.word, .delay run⟩ := by rw [piece]; rfl
  refine generation_strip_writers T p hp gate registered hnot last run hctx p le_rfl gate
    registered rfl hnot (fun r' hr' h => by simp only [IsEntry, hr', piece] at h)
    (fun b h => by
      rw [piece] at h
      cases h with
      | delayIdle _ c column _ _ => exact ⟨c, column, rfl⟩) rfl ?_
  obtain ⟨hm, hs⟩ := continuation_cells run.mode run.parity (.idle phase) run.word.bits.length
  have sub : ∀ q, q ∈ ((Tile.Construction.Passes.Delay.StructuralRouteContinuation.continuingPiece
      run.mode run.parity
      (.idle phase) 0 0 run.word.bits.length).drop
        (Tile.Construction.Passes.Delay.StructuralRouteGeometry.prefixPoints
            (32 * (run.word.bits.length : Int) - 1) 0
          (.idle phase)).length).map Prod.fst →
      q ∈ (gate.source.moves gate.frame.turn).map Prod.fst := by
    intro q hq
    rw [piece]
    simp only [SourcePiece.moves, List.map_map, Function.comp_def]
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hq
    exact List.mem_map.mpr ⟨m, List.mem_of_mem_drop hm, rfl⟩
  exact ⟨fun c hc => sub _ (hm c hc), sub _ hs⟩

/-- **DELAY continuing-tail strip writers.** -/
theorem tail_strip_writers {raw : RawSkeleton history} {N : Nat} (T : Tower raw N)
    (p : history.NonseedOccurrence) (hp : history.rank p < N)
    (gate : Occurrence) (registered : (T.1 p hp).source = .outgoing gate)
    (run : DelayRun)
    (deposit : ∃ phase bit first final, run.key = .deposit phase bit first final)
    (continuing : Tile.Construction.Passes.Delay.West.continuing run.key = true)
    (piece : gate.source = .delayTail run deposit continuing)
    (last : gate.index.val + 1 = (gate.source.moves gate.frame.turn).length)
    (context : RunContext) (frame : NativeFrame)
    (target : gate.source.handoff gate.frame = some (.outgoing context frame)) :
    StripWriters T p hp gate context frame := by
  have hkind : gate.source.context.kind = .delay run := by rw [piece]; rfl
  have target' := target
  rw [piece] at target'
  simp only [SourcePiece.handoff] at target'
  obtain ⟨rfl, rfl⟩ := generation_target gate run hkind context frame target'
  have hnot : NotOutStation gate.source := by rw [piece]; trivial
  have hctx : gate.source.context = ⟨run.word, .delay run⟩ := by rw [piece]; rfl
  -- the repaired N piece that the tail rejoins
  obtain ⟨a0, ha0, r0, h0, s0, f0, i0⟩ :=
    piece_index_writer T _ p hp rfl gate registered hnot 0 (Nat.zero_le _)
  obtain ⟨a1, ha1, b, h1, join, f1, last1⟩ :=
    join_writer T a0 (lt_of_le_of_lt ha0 hp) r0 h0 (s0 ▸ hnot) i0
      (fun h => by simp only [IsEntry, s0, piece] at h)
  rw [s0, piece] at join
  have hb : ∃ dep, b.source = .delayNew run dep := by
    generalize hbs : b.source = bs at join
    cases join with
    | delayRejoin _ dep _ => exact ⟨dep, rfl⟩
  obtain ⟨dep, hbs⟩ := hb
  refine generation_strip_writers T p hp gate registered hnot last run hctx a1
    (le_trans (le_of_lt ha1) ha0) b h1 (f1.trans f0) (by rw [hbs]; trivial)
    (fun r' hr' h => by simp only [IsEntry, hr', hbs] at h)
    (fun b' h => by
      rw [hbs] at h
      cases h with
      | delayNew _ c column _ => exact ⟨c, column, rfl⟩)
    (by rw [hbs, hctx]; rfl) ?_
  obtain ⟨hm, hs⟩ := continuation_cells run.mode run.parity run.key run.word.bits.length
  have sub : ∀ q, q ∈ ((Tile.Construction.Passes.Delay.StructuralRouteContinuation.continuingPiece
      run.mode run.parity
      run.key 0 0 run.word.bits.length).drop
        (Tile.Construction.Passes.Delay.StructuralRouteGeometry.prefixPoints
            (32 * (run.word.bits.length : Int) - 1) 0
          run.key).length).map Prod.fst →
      q ∈ (gate.source.moves gate.frame.turn).map Prod.fst := by
    intro q hq
    rw [piece]
    simp only [SourcePiece.moves, List.map_map, Function.comp_def]
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hq
    exact List.mem_map.mpr ⟨m, hm, rfl⟩
  exact ⟨fun c hc => sub _ (hm c hc), sub _ hs⟩

end Tile.Construction.Passes.Delay.StripWriters



end

-- source: Tile.Construction.Passes.Delay.GenerationAncestry
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.GenerationAncestry

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Checker.TreeStock (pos)

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

open Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

open Tile.Construction.Passes.Cbp.MaterialStep

open Tile.Construction.Passes.Out.OutgoingPassWriters

theorem genExit_kind {R : DelayRun} {s : SourcePiece} (h : GenExit R s) :
    s.context.kind = .delay R := by
  rcases h with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl

/-- A handoff into a DELAY context is a generation-zero entry or a generation exit. -/
theorem handoff_delay {piece : SourcePiece} {frame frame' : NativeFrame} {ctx : RunContext}
    (h : piece.handoff frame = some (.outgoing ctx frame')) (R : DelayRun)
    (hk : ctx.kind = .delay R) :
    R.generation = 0 ∨ ∃ R' : DelayRun, GenExit R' piece ∧ R'.next = R := by
  cases piece with
  | bterm word side odd exit =>
      simp only [SourcePiece.handoff, Option.some.injEq, HandoffTarget.outgoing.injEq] at h
      obtain ⟨rfl, -⟩ := h
      cases hk
  | lift1 word p key live =>
      simp only [SourcePiece.handoff, Option.some.injEq, HandoffTarget.outgoing.injEq] at h
      obtain ⟨rfl, -⟩ := h
      cases hk
  | copy word p pass mode =>
      simp only [SourcePiece.handoff] at h
      split_ifs at h <;>
      · simp only [Option.some.injEq, HandoffTarget.outgoing.injEq] at h
        obtain ⟨rfl, -⟩ := h
        cases hk
  | travelRoute word p mode key live =>
      simp only [SourcePiece.handoff, travelReceiver, Option.some.injEq] at h
      split at h
      · simp only [HandoffTarget.outgoing.injEq] at h
        obtain ⟨rfl, -⟩ := h
        cases hk
      · simp only [HandoffTarget.outgoing.injEq] at h
        obtain ⟨rfl, -⟩ := h
        cases hk
        exact Or.inl rfl
      · simp only [HandoffTarget.outgoing.injEq] at h
        obtain ⟨rfl, -⟩ := h
        cases hk
      · simp only [HandoffTarget.outgoing.injEq] at h
        obtain ⟨rfl, -⟩ := h
        cases hk
  | delayIdle run phase key =>
      simp only [SourcePiece.handoff, Option.some.injEq, HandoffTarget.outgoing.injEq] at h
      obtain ⟨rfl, -⟩ := h
      cases hk
      exact Or.inr ⟨run, Or.inl ⟨phase, key, rfl⟩, rfl⟩
  | delayTail run deposit continuing =>
      simp only [SourcePiece.handoff, Option.some.injEq, HandoffTarget.outgoing.injEq] at h
      obtain ⟨rfl, -⟩ := h
      cases hk
      exact Or.inr ⟨run, Or.inr ⟨deposit, continuing, rfl⟩, rfl⟩
  | delayNew run deposit =>
      simp only [SourcePiece.handoff] at h
      split at h
      · simp only [Option.some.injEq, HandoffTarget.outgoing.injEq] at h
        obtain ⟨rfl, -⟩ := h
        cases hk
      · cases h
  | tdmRoute word pass mode p =>
      simp only [SourcePiece.handoff] at h
      split_ifs at h
      · simp only [Option.some.injEq, HandoffTarget.outgoing.injEq] at h
        obtain ⟨rfl, -⟩ := h
        cases hk
      · simp only [Option.some.injEq, HandoffTarget.outgoing.injEq] at h
        obtain ⟨rfl, -⟩ := h
        cases hk
        exact Or.inl rfl
  | tdnRoute word pass p =>
      simp only [SourcePiece.handoff] at h
      split_ifs at h
      · simp only [Option.some.injEq, HandoffTarget.outgoing.injEq] at h
        obtain ⟨rfl, -⟩ := h
        cases hk
      · cases h
  | outStation | outExtra | travelStation | delayStation | tdmStation | tdnStation =>
      simp [SourcePiece.handoff] at h

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

/-- **Previous generation.** -/
theorem prev_generation {raw : RawSkeleton history} {N : Nat} (T : Tower raw N) :
    ∀ (n : Nat) (p : history.NonseedOccurrence) (hp : history.rank p < N),
      history.rank p = n →
      ∀ (r : Occurrence), (T.1 p hp).source = .outgoing r →
      ∀ (R : DelayRun), r.source.context.kind = .delay R → 0 < R.generation →
        ∃ (a : history.NonseedOccurrence) (ha : history.rank a < history.rank p)
          (y : Occurrence) (R' : DelayRun),
          (T.1 a (lt_trans ha hp)).source = .outgoing y ∧ GenExit R' y.source ∧
          y.index.val + 1 = (y.source.moves y.frame.turn).length ∧ R'.next = R := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro p hp hn r registered R hk hg
    obtain ⟨_, ⟨_, hseedC, hbirthC⟩, _, _⟩ := T.2 p hp
    cases href : (raw.parent p).atom.ref with
    | seed a =>
      have initial := hseedC a href
      rw [registered] at initial
      exact (initial : False).elim
    | birth b =>
      obtain ⟨parent, earlier, _, edge⟩ := hbirthC b href
      rw [registered] at edge
      generalize hparent : (restrict T.1 p hp parent earlier).source = source at edge
      cases edge with
      | dispatchOutgoing previous _ successor =>
        obtain ⟨_, _, _, _, _, kind, _⟩ :=
          Tile.Construction.Passes.Fan.OutgoingExitCapCover.fan_outgoing_join_data successor
        rw [kind] at hk
        cases hk
      | outgoing previous _ successor =>
        have below : ∀ (r' : Occurrence), r'.source.context = r.source.context →
            (T.1 parent (lt_trans earlier hp)).source = .outgoing r' →
            ∃ (a : history.NonseedOccurrence) (ha : history.rank a < history.rank p)
              (y : Occurrence) (R' : DelayRun),
              (T.1 a (lt_trans ha hp)).source = .outgoing y ∧ GenExit R' y.source ∧
              y.index.val + 1 = (y.source.moves y.frame.turn).length ∧ R'.next = R := by
          intro r' hctx hr'
          obtain ⟨a, ha, y, R', hy, hex, hl, hnext⟩ :=
            ih (history.rank parent) (hn ▸ earlier) parent (lt_trans earlier hp) rfl r' hr' R
              (by rw [hctx]; exact hk) hg
          exact ⟨a, lt_trans ha earlier, y, R', hy, hex, hl, hnext⟩
        cases hgraph : successor.graph with
        | serial source _ _ _ =>
          exact below previous (by rw [source]) hparent
        | pending _ _ refine _ =>
          unfold PendingRefinement at refine
          split at refine
          · rename_i hc
            rw [hc] at hk
            simp [SourcePiece.context] at hk
          · exact refine.elim
        | join join _ _ _ _ =>
          exact below previous join.context_eq hparent
        | handoff target last _ _ =>
          rcases handoff_delay target R hk with h0 | ⟨R', hex, hnext⟩
          · omega
          · exact ⟨parent, earlier, previous, R', hparent, hex, last, hnext⟩

theorem next_with (R' : DelayRun) (R : DelayRun) (h : R'.next = R) (g : Nat)
    (hg : R'.generation = g) : R' = { R with generation := g } := by
  subst h hg
  rfl

/-- **Earlier generation exits.** -/
theorem gen_exit {raw : RawSkeleton history} {N : Nat} (T : Tower raw N) :
    ∀ (d : Nat) (p : history.NonseedOccurrence) (hp : history.rank p < N)
      (r : Occurrence), (T.1 p hp).source = .outgoing r →
      ∀ (R : DelayRun), r.source.context.kind = .delay R →
      ∀ g : Nat, g + 1 + d = R.generation →
        ∃ (a : history.NonseedOccurrence) (ha : history.rank a < history.rank p)
          (y : Occurrence),
          (T.1 a (lt_trans ha hp)).source = .outgoing y ∧
          GenExit { R with generation := g } y.source ∧
          y.index.val + 1 = (y.source.moves y.frame.turn).length := by
  intro d
  induction d with
  | zero =>
    intro p hp r registered R hk g hg
    obtain ⟨a, ha, y, R', hy, hex, hl, hnext⟩ :=
      prev_generation T _ p hp rfl r registered R hk (by omega)
    have hR' : R'.generation = g := by
      have := congrArg DelayRun.generation hnext
      simp only [DelayRun.next] at this
      omega
    rw [next_with R' R hnext g hR'] at hex
    exact ⟨a, ha, y, hy, hex, hl⟩
  | succ d ih =>
    intro p hp r registered R hk g hg
    obtain ⟨a, ha, y, R', hy, hex, hl, hnext⟩ :=
      prev_generation T _ p hp rfl r registered R hk (by omega)
    have hR' : R'.generation = g + 1 + d := by
      have := congrArg DelayRun.generation hnext
      simp only [DelayRun.next] at this
      omega
    obtain ⟨a', ha', y', hy', hex', hl'⟩ :=
      ih a (lt_trans ha hp) y hy R' (genExit_kind hex) g hR'.symm
    have e : ({ R' with generation := g } : DelayRun) = { R with generation := g } := by
      subst hnext
      rfl
    rw [e] at hex'
    exact ⟨a', lt_trans ha' ha, y', hy', hex', hl'⟩

/-- **Earlier deposit pieces.** An earlier deposit generation of an actual DELAY run has an
actual completed deposit piece. -/
theorem deposit_writer {raw : RawSkeleton history} {N : Nat} (T : Tower raw N)
    (p : history.NonseedOccurrence) (hp : history.rank p < N)
    (r : Occurrence) (registered : (T.1 p hp).source = .outgoing r)
    (R : DelayRun) (hk : r.source.context.kind = .delay R)
    (g : Nat) (hg : g < R.generation)
    (ph : Nat) (bit first final : Bool)
    (hkey : ({ R with generation := g } : DelayRun).key = .deposit ph bit first final) :
    ∃ (a : history.NonseedOccurrence) (ha : history.rank a < history.rank p)
      (b : Occurrence) (dep : ∃ phase bit first final,
        ({ R with generation := g } : DelayRun).key = .deposit phase bit first final),
      (T.1 a (lt_trans ha hp)).source = .outgoing b ∧
      b.source = .delayNew { R with generation := g } dep ∧
      b.index.val + 1 = (b.source.moves b.frame.turn).length := by
  obtain ⟨a, ha, y, hy, hex, -⟩ :=
    gen_exit T (R.generation - g - 1) p hp r registered R hk g (by omega)
  rcases hex with ⟨phase, key, hs⟩ | ⟨dep, cont, hs⟩
  · rw [hkey] at key
    cases key
  · have hnot : NotOutStation y.source := by rw [hs]; trivial
    obtain ⟨a0, ha0, y0, h0, s0, f0, i0⟩ :=
      piece_index_writer T _ a (lt_trans ha hp) rfl y hy hnot 0 (Nat.zero_le _)
    obtain ⟨a1, ha1, b, h1, join, -, last⟩ :=
      join_writer T a0 (lt_of_le_of_lt ha0 (lt_trans ha hp)) y0 h0 (s0 ▸ hnot) i0
        (fun h => by simp only [IsEntry, s0, hs] at h)
    rw [s0, hs] at join
    have hb : b.source = .delayNew { R with generation := g } dep := by
      generalize hbs : b.source = bs at join
      cases join with
      | delayRejoin => rfl
    exact ⟨a1, lt_trans ha1 (lt_of_le_of_lt ha0 ha), b, dep, h1, hb, last⟩

end Tile.Construction.Passes.Delay.GenerationAncestry



end

-- source: Tile.Construction.Passes.Out.StripWriters
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Out.StripWriters

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Checker.TreeStock (pos)

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

open Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Tower.BlockedOccupied

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

open Tile.Construction.Passes.Cbp.MaterialStep

open Tile.Construction.Passes.Out.OutgoingPassWriters

open Tile.Construction.Passes.Out.OutgoingStationChain

open Tile.Construction.Passes.Out.OutgoingStripCover

open Tile.Construction.Passes.Tdn.StripWriters

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

theorem pending_context {parent child : Occurrence} (h : PendingRefinement parent child) :
    parent.source.context = child.source.context := by
  unfold PendingRefinement at h
  split at h
  · rename_i w d p c before w' d' p' c' after hp hc
    obtain ⟨rfl, rfl, rfl, -⟩ := h
    rw [hp, hc]
    rfl
  · exact h.elim

/-- **Prefix writers.** Every earlier source cell of an actual registered outgoing occurrence has an
actual registered writer of the same run context and frame, not later. -/
theorem prefix_writer {raw : RawSkeleton history} {N : Nat} (T : Tower raw N) :
    ∀ (n : Nat) (p : history.NonseedOccurrence) (hp : history.rank p < N),
      history.rank p = n →
      ∀ (r : Occurrence), (T.1 p hp).source = .outgoing r →
      ∀ (k : Nat) (m : StringMove), (r.source.moves r.frame.turn)[k]? = some m →
        k ≤ r.index.val →
        ∃ (a : history.NonseedOccurrence) (ha : history.rank a ≤ history.rank p)
          (w : Occurrence),
          (T.1 a (lt_of_le_of_lt ha hp)).source = .outgoing w ∧
          w.source.context = r.source.context ∧ w.frame = r.frame ∧
          w.position = r.frame.place m.1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro p hp hn r registered k m hm hk
    by_cases same : k = r.index.val
    · refine ⟨p, le_rfl, r, registered, rfl, rfl, ?_⟩
      unfold Occurrence.position Occurrence.localMove
      subst same
      rw [List.getElem?_eq_getElem r.index.isLt] at hm
      rw [Option.some.inj hm]
    have positive : 0 < r.index.val := by omega
    obtain ⟨_, ⟨_, hseedC, hbirthC⟩, _, _⟩ := T.2 p hp
    cases href : (raw.parent p).atom.ref with
    | seed a =>
      have initial := hseedC a href
      rw [registered] at initial
      exact (initial : False).elim
    | birth b =>
      obtain ⟨parent, earlier, _, edge⟩ := hbirthC b href
      rw [registered] at edge
      generalize hparent : (restrict T.1 p hp parent earlier).source = source at edge
      cases edge with
      | dispatchOutgoing previous _ successor =>
        have := outgoingJoin_first successor.graph
        omega
      | outgoing previous _ successor =>
        rcases successor.graph with ⟨hs, hf, hi, -⟩ | ⟨hf, hi, refine, -⟩ |
            ⟨-, -, -, first, -⟩ | ⟨-, -, first, -⟩
        · have hm' : (previous.source.moves previous.frame.turn)[k]? = some m := by
            rw [hs, hf]; exact hm
          obtain ⟨a, ha, w, hw, ws, wf, wpos⟩ :=
            ih (history.rank parent) (hn ▸ earlier) parent (lt_trans earlier hp) rfl
              previous hparent k m hm' (by omega)
          exact ⟨a, le_trans ha (le_of_lt earlier), w, hw, ws.trans (congrArg _ hs),
            wf.trans hf, by rw [wpos, hf]⟩
        · have htake := congrArg (fun l : List StringMove => l[k]?) (outgoing_pending refine)
          have hk' : k < previous.index.val + 1 := by omega
          simp only [List.getElem?_take, hk', if_true] at htake
          have hm' : (previous.source.moves previous.frame.turn)[k]? = some m := by
            rw [htake]; exact hm
          obtain ⟨a, ha, w, hw, ws, wf, wpos⟩ :=
            ih (history.rank parent) (hn ▸ earlier) parent (lt_trans earlier hp) rfl
              previous hparent k m hm' (by omega)
          exact ⟨a, le_trans ha (le_of_lt earlier), w, hw, ws.trans (pending_context refine),
            wf.trans hf, by rw [wpos, hf]⟩
        · omega
        · omega

/-- Descending an actual registered OUT station to its index-zero registration keeps the
column and the inherited output prefix. -/
theorem out_station_zero {raw : RawSkeleton history} {N : Nat} (T : Tower raw N)
    (word : WordVersion) (side : Fin 4) (odd : Bool) :
    ∀ (n : Nat) (p : history.NonseedOccurrence) (hp : history.rank p < N),
      history.rank p = n →
      ∀ (r : Occurrence), (T.1 p hp).source = .outgoing r →
      ∀ (c : Fin word.bits.length) (trace : OutColumn side odd word.bits c),
        r.source = .outStation word side odd c trace →
        ∃ (a : history.NonseedOccurrence) (ha : history.rank a ≤ history.rank p)
          (r0 : Occurrence) (c0 : Fin word.bits.length) (trace0 : OutColumn side odd word.bits c0),
          (T.1 a (lt_of_le_of_lt ha hp)).source = .outgoing r0 ∧
          r0.source = .outStation word side odd c0 trace0 ∧ r0.index.val = 0 ∧
          r0.frame = r.frame ∧ c0.val = c.val ∧ trace0.writtenPrefix = trace.writtenPrefix := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro p hp hn r registered c trace piece
    by_cases zero : r.index.val = 0
    · exact ⟨p, le_rfl, r, c, trace, registered, piece, zero, rfl, rfl, rfl⟩
    obtain ⟨_, ⟨_, hseedC, hbirthC⟩, _, _⟩ := T.2 p hp
    cases href : (raw.parent p).atom.ref with
    | seed a =>
      have initial := hseedC a href
      rw [registered] at initial
      exact (initial : False).elim
    | birth b =>
      obtain ⟨parent, earlier, _, edge⟩ := hbirthC b href
      rw [registered] at edge
      generalize hparent : (restrict T.1 p hp parent earlier).source = source at edge
      cases edge with
      | dispatchOutgoing previous _ successor =>
        exact (zero (outgoingJoin_first successor.graph)).elim
      | outgoing previous _ successor =>
        rcases successor.graph with ⟨hs, hf, hi, -⟩ | ⟨hf, hi, refine, -⟩ |
            ⟨-, -, -, first, -⟩ | ⟨-, -, first, -⟩
        · obtain ⟨a, ha, r0, c0, trace0, h0, s0, i0, f0, cv, wp⟩ :=
            ih (history.rank parent) (hn ▸ earlier) parent (lt_trans earlier hp) rfl
              previous hparent c trace (hs.trans piece)
          exact ⟨a, le_trans ha (le_of_lt earlier), r0, c0, trace0, h0, s0, i0, f0.trans hf, cv, wp⟩
        · unfold PendingRefinement at refine
          split at refine
          · rename_i w' d' p' c' before w'' d'' p'' c'' after hb ha'
            rw [piece] at ha'
            cases ha'
            obtain ⟨rfl, rfl, rfl, hcol, -, hwp, -⟩ := refine
            obtain ⟨a, ha, r0, c0, trace0, h0, s0, i0, f0, cv, wp⟩ :=
              ih (history.rank parent) (hn ▸ earlier) parent (lt_trans earlier hp) rfl
                previous hparent c' before hb
            exact ⟨a, le_trans ha (le_of_lt earlier), r0, c0, trace0, h0, s0, i0, f0.trans hf,
              cv.trans hcol, wp.trans hwp⟩
          · exact refine.elim
        · exact (zero first).elim
        · exact (zero first).elim

/-- An index-zero registration of a nonzero OUT column was joined from the completed previous
column, with the source's written relation. -/
theorem out_station_prev {raw : RawSkeleton history} {N : Nat} (T : Tower raw N)
    (word : WordVersion) (side : Fin 4) (odd : Bool)
    (p : history.NonseedOccurrence) (hp : history.rank p < N)
    (r : Occurrence) (registered : (T.1 p hp).source = .outgoing r)
    (c : Fin word.bits.length) (trace : OutColumn side odd word.bits c)
    (piece : r.source = .outStation word side odd c trace) (zero : r.index.val = 0)
    (positive : 0 < c.val) :
    ∃ (a : history.NonseedOccurrence) (ha : history.rank a < history.rank p)
      (b : Occurrence) (c1 : Fin word.bits.length) (trace1 : OutColumn side odd word.bits c1),
      (T.1 a (lt_trans ha hp)).source = .outgoing b ∧
      b.source = .outStation word side odd c1 trace1 ∧
      b.index.val + 1 = (b.source.moves b.frame.turn).length ∧ b.frame = r.frame ∧
      c.val = c1.val + 1 ∧ trace.writtenPrefix = trace1.writtenPrefix ++ [trace1.row.bp] := by
  obtain ⟨_, ⟨_, hseedC, hbirthC⟩, _, _⟩ := T.2 p hp
  cases href : (raw.parent p).atom.ref with
  | seed a =>
    have initial := hseedC a href
    rw [registered] at initial
    exact (initial : False).elim
  | birth m =>
    obtain ⟨parent, earlier, _, edge⟩ := hbirthC m href
    rw [registered] at edge
    generalize hparent : (restrict T.1 p hp parent earlier).source = source at edge
    cases edge with
    | dispatchOutgoing previous _ successor =>
      have join := successor.graph
      unfold Dispatch.OutgoingJoin at join
      split at join
      · rename_i root live bay word' side' odd' column trace' hps hcs
        rw [piece] at hcs
        cases hcs
        omega
      · exact join.elim
    | outgoing previous _ successor =>
      rcases successor.graph with ⟨-, -, hi, -⟩ | ⟨-, hi, -, -⟩ |
          ⟨join, frame, last, -, -⟩ | ⟨target, last, first, -⟩
      · omega
      · omega
      · rw [piece] at join
        generalize hbs : previous.source = bs at join
        cases join with
        | outNext _ _ _ c1 _ before _ column _ written =>
          exact ⟨parent, earlier, previous, c1, before, hparent, hbs, last, frame, column, written⟩
      · have entry := Tile.Construction.Passes.Delay.HandoffEntry.handoffEntry code hcode hseed
          previous r successor
          target last first
        simp only [IsEntry, piece] at entry
        omega

/-- **OUT column chain.** From an actual completed registered OUT station, every earlier or
equal column has an actual completed registered station of the same frame whose committed output prefix
is a prefix of this station's committed output. -/
theorem out_chain {raw : RawSkeleton history} {N : Nat} (T : Tower raw N)
    (word : WordVersion) (side : Fin 4) (odd : Bool) :
    ∀ (n : Nat) (p : history.NonseedOccurrence) (hp : history.rank p < N)
      (r : Occurrence) (c : Fin word.bits.length) (trace : OutColumn side odd word.bits c),
      c.val = n → (T.1 p hp).source = .outgoing r →
      r.source = .outStation word side odd c trace →
      r.index.val + 1 = (r.source.moves r.frame.turn).length →
      ∀ c' : Nat, c' ≤ c.val →
        ∃ (a : history.NonseedOccurrence) (ha : history.rank a ≤ history.rank p)
          (s : Occurrence) (d : Fin word.bits.length) (trace' : OutColumn side odd word.bits d),
          (T.1 a (lt_of_le_of_lt ha hp)).source = .outgoing s ∧
          s.source = .outStation word side odd d trace' ∧
          s.index.val + 1 = (s.source.moves s.frame.turn).length ∧ s.frame = r.frame ∧
          d.val = c' ∧
          trace'.writtenPrefix ++ [trace'.row.bp] <+: trace.writtenPrefix ++ [trace.row.bp] := by
  intro n
  induction n with
  | zero =>
    intro p hp r c trace hc registered piece last c' hc'
    have : c' = c.val := by omega
    exact ⟨p, le_rfl, r, c, trace, registered, piece, last, rfl, this.symm, List.prefix_refl _⟩
  | succ n ih =>
    intro p hp r c trace hc registered piece last c' hc'
    by_cases same : c' = c.val
    · exact ⟨p, le_rfl, r, c, trace, registered, piece, last, rfl, same.symm, List.prefix_refl _⟩
    obtain ⟨a0, ha0, r0, c0, trace0, h0, s0, i0, f0, cv, wp⟩ :=
      out_station_zero T word side odd _ p hp rfl r registered c trace piece
    obtain ⟨a1, ha1, b, c1, trace1, h1, s1, l1, f1, col, written⟩ :=
      out_station_prev T word side odd a0 (lt_of_le_of_lt ha0 hp) r0 h0 c0 trace0 s0 i0
        (by omega)
    obtain ⟨a, ha, s', d, trace', hs, ss, ls, fs, dv, pre⟩ :=
      ih a1 (lt_trans ha1 (lt_of_le_of_lt ha0 hp)) b c1 trace1 (by omega) h1 s1 l1 c'
        (by omega)
    refine ⟨a, le_trans ha (le_trans (le_of_lt ha1) ha0), s', d, trace', hs, ss, ls,
      fs.trans (f1.trans f0), dv, ?_⟩
    refine pre.trans ?_
    rw [← written, wp]
    exact List.prefix_append _ _

/-- The keyed-return marker of segment `c`, in closed form. -/
theorem marker_P (c L : Nat) (hL : 0 < L) :
    Tile.Construction.Passes.Out.BtermLiftJ.P ((if decide (c + 1 = L - 1 + 1) then ((0, 18, 1) : Tile.Construction.Passes.Out.BtermLiftJ.Pt)
        else (0, 19, 0)) + Tile.Construction.Passes.Out.BtermLiftJ.sh (c + 1)) =
      pos (32 * (c : Int) + 31) (if decide (c + 1 = L) then 18 else 19)
        (if decide (c + 1 = L) then 1 else 0) := by
  have hd : decide (c + 1 = L - 1 + 1) = decide (c + 1 = L) := by
    congr 1; apply propext; omega
  rw [hd]
  cases decide (c + 1 = L) <;> funext d <;> fin_cases d <;>
    simp [Tile.Construction.Passes.Out.BtermLiftJ.P, Tile.Construction.Passes.Out.BtermLiftJ.sh,
        pos] <;> ring

theorem stop_P : pos 0 17 0 + pos (-1) 8 4 =
    Tile.Construction.Passes.Out.BtermLiftJ.P ((0, 25, 4) +
        Tile.Construction.Passes.Out.BtermLiftJ.sh 0) := by
  funext d
  fin_cases d <;> simp [pos, Tile.Construction.Passes.Out.BtermLiftJ.P,
      Tile.Construction.Passes.Out.BtermLiftJ.sh]

theorem bterm_target (gate : Occurrence) (word : WordVersion) (side : Fin 4) (odd : Bool)
    (exit : OutExit word side odd) (piece : gate.source = .bterm word side odd exit)
    (context : RunContext) (frame : NativeFrame)
    (target : gate.source.handoff gate.frame = some (.outgoing context frame)) :
    context.word.bits = exit.trace.writtenPrefix ++ [exit.trace.row.bp] ∧
      frame = gate.frame.shift (pos 0 17 0) := by
  rw [piece] at target
  simp only [SourcePiece.handoff, Option.some.injEq, HandoffTarget.outgoing.injEq] at target
  obtain ⟨rfl, rfl⟩ := target
  exact ⟨by simp only [WordVersion.write, SourcePiece.output], rfl⟩

/-- **BTERM strip writers.** -/
theorem bterm_strip_writers {raw : RawSkeleton history} {N : Nat} (T : Tower raw N)
    (p : history.NonseedOccurrence) (hp : history.rank p < N)
    (gate : Occurrence) (registered : (T.1 p hp).source = .outgoing gate)
    (word : WordVersion) (side : Fin 4) (odd : Bool) (exit : OutExit word side odd)
    (piece : gate.source = .bterm word side odd exit)
    (last : gate.index.val + 1 = (gate.source.moves gate.frame.turn).length)
    (context : RunContext) (frame : NativeFrame)
    (target : gate.source.handoff gate.frame = some (.outgoing context frame)) :
    StripWriters T p hp gate context frame := by
  obtain ⟨hbits, rfl⟩ := bterm_target gate word side odd exit piece context frame target
  have hnot : NotOutStation gate.source := by rw [piece]; trivial
  have hctx : gate.source.context = ⟨word, .out side odd⟩ := by rw [piece]; rfl
  have hL : word.bits.length = exit.column.val + 1 := exit.final.symm
  have hplen := Tile.Construction.Passes.Cbp.NonzeroCbpReadGeometry.cbpColumn_prefix_length
      exit.trace
  have hlen : context.word.bits.length = word.bits.length := by
    rw [hbits, List.length_append, List.length_singleton, hplen]; omega
  -- the extra piece and the completed final station
  obtain ⟨a0, ha0, r0, h0, s0, f0, i0⟩ :=
    piece_index_writer T _ p hp rfl gate registered hnot 0 (Nat.zero_le _)
  obtain ⟨a1, ha1, b, h1, join1, f1, -⟩ :=
    join_writer T a0 (lt_of_le_of_lt ha0 hp) r0 h0 (s0 ▸ hnot) i0
      (fun h => by simp only [IsEntry, s0, piece] at h)
  rw [s0, piece] at join1
  have hb : b.source = .outExtra word side odd exit := by
    generalize hbs : b.source = bs at join1
    cases join1 with
    | outBody => rfl
  obtain ⟨a2, ha2, r1, h2, s1, f2, i1⟩ :=
    piece_index_writer T _ a1 (lt_trans ha1 (lt_of_le_of_lt ha0 hp)) rfl b h1
      (by rw [hb]; trivial) 0 (Nat.zero_le _)
  obtain ⟨a3, ha3, b2, h3, join2, f3, last2⟩ :=
    join_writer T a2 (lt_of_le_of_lt ha2 (lt_trans ha1 (lt_of_le_of_lt ha0 hp))) r1 h2
      (by rw [s1, hb]; trivial) i1 (fun h => by simp only [IsEntry, s1, hb] at h)
  rw [s1, hb] at join2
  have hb2 : b2.source = .outStation word side odd exit.column exit.trace := by
    generalize hbs : b2.source = bs at join2
    cases join2 with
    | outReset => rfl
  have ha3p : history.rank a3 ≤ history.rank p :=
    le_trans (le_of_lt ha3) (le_trans ha2 (le_trans (le_of_lt ha1) ha0))
  have f2' : b2.frame = gate.frame := f3.trans (f2.trans (f1.trans f0))
  let W : Position 3 → Prop := fun q =>
    ∃ (a : history.NonseedOccurrence) (ha : history.rank a ≤ history.rank p) (w : Occurrence),
      (T.1 a (lt_of_le_of_lt ha hp)).source = .outgoing w ∧
      w.source.context = gate.source.context ∧ w.frame = gate.frame ∧
      w.position = gate.frame.place q
  have hroute : ∀ q, q ∈ (Tile.Construction.Passes.Out.BtermLiftJ.bodyM (word.bits.length - 1)).map
      Prod.fst → W q := by
    intro q hq
    refine route_site_writer T p hp gate registered hnot last q ?_
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hq
    rw [piece]
    simp only [SourcePiece.moves, List.map_map, Function.comp_def]
    exact List.mem_map.mpr ⟨m, hm, rfl⟩
  obtain ⟨hmarker, hstopCell⟩ := Tile.Construction.Travel.StripWriters.bodyM_cells
      (word.bits.length - 1)
  refine Tile.Construction.Travel.StripWriters.strip_writers_of_cells T p hp gate context
      (pos 0 17 0) W
    (fun q h => h) ?_ ?_ ?_ ?_
  · -- read: the store slot of the completed station of that column
    intro column
    obtain ⟨cv, hcv⟩ : ∃ cv, column.val = cv := ⟨_, rfl⟩
    have hc : cv < word.bits.length := by rw [← hcv, ← hlen]; exact column.isLt
    obtain ⟨a, ha, st, d, trace', hs, ss, ls, fs, dv, pre⟩ :=
      out_chain T word side odd _ a3 (lt_of_le_of_lt ha3p hp) b2 exit.column exit.trace rfl h3
        hb2 last2 cv (by omega)
    have hbit := Tile.Construction.Passes.Cbp.NonzeroCbpReadGeometry.cbpColumn_written_of_prefix
        trace'
      (exit.trace.writtenPrefix ++ [exit.trace.row.bp]) pre
    have hj : cv < (exit.trace.writtenPrefix ++ [exit.trace.row.bp]).length := by
      rw [← hbits]; rw [hlen]; exact hc
    have hbv : context.word.bits.get column = trace'.row.bp := by
      rw [Tile.Construction.Tower.PredCell.get_congr_list hbits column ⟨cv, hj⟩ hcv]
      rw [dv, List.getElem?_eq_getElem hj] at hbit
      exact Option.some.inj hbit
    obtain ⟨slot, hslot, hslot1⟩ :=
      Tile.Construction.Passes.Cbp.NonzeroCbpReadGeometry.cbp_store_mem side odd trace'.row.b
          trace'.row.bp
    obtain ⟨k, hk, hkget⟩ := List.mem_iff_getElem.mp hslot
    have hmove : (st.source.moves st.frame.turn)[k]? = some
        (Position.translate (cbpStationOrigin side odd word.bits.length d.val) slot.1,
          Tile.Construction.Frames.Frozen.tile (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex
              side)
            (GlueLift.liftTile (fun l => Tile.Construction.Family.SelectSpelling.spell side
                (odd, l))
              ((cbpData side odd).tile slot.2.1 trace'.row))) := by
      rw [ss]
      simp only [SourcePiece.moves, List.getElem?_map, List.getElem?_eq_getElem hk, hkget,
        Option.map_some]
    have hklen : k < (st.source.moves st.frame.turn).length := by
      rw [ss]; simpa [SourcePiece.moves] using hk
    obtain ⟨a', ha', w, hw, ws, wf, wpos⟩ :=
      prefix_writer T _ a (lt_of_le_of_lt (le_trans ha ha3p) hp) rfl st hs k _ hmove (by omega)
    refine ⟨a', le_trans ha' (le_trans ha ha3p), w, hw, ?_, wf.trans (fs.trans f2'), ?_⟩
    · rw [ws, ss, hctx]; rfl
    · have e : pos 2 (if trace'.row.bp then 17 else 19) 0 =
          pos 2 (Tile.Construction.Passes.Delay.Store.sourceStoreY trace'.row.bp + 1) 0 := by
        rw [Tile.Construction.Passes.Lift.CopyStripWriters.store_height]
      rw [wpos, fs, f2']
      dsimp only
      rw [hslot1, e, Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin_eq, dv,
        Tile.Construction.Travel.StripWriters.read_cell_eq _ _ hc, hbv, hcv, hlen]
  · intro column
    obtain ⟨cv, hcv⟩ : ∃ cv, column.val = cv := ⟨_, rfl⟩
    have hc : cv < word.bits.length := by rw [← hcv, ← hlen]; exact column.isLt
    simp only [hcv, hlen]
    rw [Tile.Construction.Passes.Delay.StripWriters.exit_local0 cv _ hc, ← marker_P cv _ (by omega)]
    exact hroute _ (hmarker cv (by omega))
  · simp only [hlen]
    have hc : word.bits.length - 1 < word.bits.length := by omega
    rw [Tile.Construction.Passes.Delay.StripWriters.cap_local0 _ (by omega),
      Tile.Construction.Passes.Delay.StripWriters.exit_local0 _ _ hc, ← marker_P _ _ (by omega)]
    exact hroute _ (hmarker _ (le_refl _))
  · rw [stop_P]
    exact hroute _ hstopCell

end Tile.Construction.Passes.Out.StripWriters



end

-- source: Tile.Construction.Passes.Delay.FinalStripWriters
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.FinalStripWriters

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Checker.TreeStock (pos)

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

open Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

open Tile.Construction.Passes.Cbp.MaterialStep

open Tile.Construction.Passes.Out.OutgoingPassWriters

open Tile.Construction.Passes.Out.OutgoingStripCover

open Tile.Construction.Passes.Delay.Generation Tile.Construction.Passes.Delay.GenerationAncestry

open Tile.Construction.Passes.Delay.FinalCells

/-- The deposit schedule arithmetic. -/
theorem arith (m : Nat) :
    17 * (Tile.Construction.Passes.Delay.Transducer.phasePass m : Int) +
      Tile.Construction.Passes.Delay.StructuralRouteGeometry.depositOffset
          (Tile.Construction.Passes.Delay.Transducer.phasePass m % 32) =
      32 * (m : Int) + 17 := by
  unfold Tile.Construction.Passes.Delay.Transducer.phasePass
      Tile.Construction.Passes.Delay.StructuralRouteGeometry.depositOffset
  omega

theorem turned_place (run : DelayRun) (q : Position 3) :
    run.turnedFrame.place q = run.entryFrame.place
      (pos (32 * (run.original.bits.length : Int) + 12 + q 1)
        (32 * (run.original.bits.length : Int) - 12 - q 0) (q 2)) := by
  rcases run with ⟨original, ⟨origin, turn⟩, mode, parity, generation⟩
  fin_cases turn <;> funext d <;> fin_cases d <;>
    simp [DelayRun.turnedFrame, NativeFrame.place,
      QuarterTurn.rotatePosition, Tile.Construction.Native.QT.rhoPow,
          Tile.Construction.Native.QT.comp, Tile.Construction.Native.QT.rho,
      Position.translate, pos, Matrix.vecHead, Matrix.vecTail,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] <;> omega

theorem gen_place (R : DelayRun) (q : Position 3) :
    R.frame.place q = R.entryFrame.place (pos 0 (17 * (R.generation : Int)) 0 + q) :=
  Tile.Construction.Tower.PredCell.shift_place R.entryFrame _ q

/-- The final handoff. -/
theorem final_target (gate : Occurrence) (run : DelayRun)
    (dep : ∃ phase bit first final, run.key = .deposit phase bit first final)
    (piece : gate.source = .delayNew run dep) (context : RunContext) (frame : NativeFrame)
    (target : gate.source.handoff gate.frame = some (.outgoing context frame)) :
    (∃ phase bit first, run.key = .deposit phase bit first true) ∧
      context.word.bits = run.original.bits ∧ frame = run.turnedFrame := by
  rw [piece] at target
  simp only [SourcePiece.handoff] at target
  split at target
  · rename_i phase bit first heq
    simp only [Option.some.injEq, HandoffTarget.outgoing.injEq] at target
    obtain ⟨rfl, rfl⟩ := target
    exact ⟨⟨phase, bit, first, heq⟩, rfl, rfl⟩
  · cases target

/-- An actual final gate sits at the last generation. -/
theorem final_generation (run : DelayRun) (hw : Stoppable run.original.bits)
    (hg : run.generation ≤ lastGeneration run.original.bits)
    {phase : Nat} {bit first : Bool} (hk : run.key = .deposit phase bit first true) :
    run.generation = lastGeneration run.original.bits := by
  rcases Nat.lt_or_eq_of_le hg with hlt | heq
  · exfalso
    obtain ⟨ph, hph⟩ := (Tile.Construction.Passes.Delay.Word.stage_stop _ hw.1 hw.2).1 _ hlt
    rw [← run_key_eq, hk] at hph
    rcases hph with h | ⟨_, _, h⟩ <;> cases h
  · exact heq

/-- The key of output `m`. -/
theorem deposit_key (run : DelayRun) (hw : Stoppable run.original.bits) (m : Nat)
    (hm : m < run.original.bits.length) :
    ({ run with generation := Tile.Construction.Passes.Delay.Transducer.phasePass m } :
        DelayRun).key =
      .deposit (Tile.Construction.Passes.Delay.Transducer.phasePass m % 32)
        ((run.original.bits[run.original.bits.length - 1 - m]?).getD false)
        (decide (m = 0)) (decide (m = run.original.bits.length - 1)) := by
  rw [run_key_eq]
  exact (Tile.Construction.Passes.Delay.Word.stage_keys run.original.bits hw.1 hw.2).1 m hm

/-- The literal cell of a deposit occurrence. -/
theorem deposit_position (w : Occurrence) (R : DelayRun)
    (dep : ∃ phase bit first final, R.key = .deposit phase bit first final)
    (hs : w.source = .delayNew R dep)
    (i : Fin (Tile.Construction.Passes.Delay.DepositRepairStock.newPoints
        (depositParams R dep)).length)
    (hi : w.index.val = i.val) :
    w.position = w.frame.place (Position.translate
      (columnOrigin R.word.bits.length (R.word.bits.length - 1))
      (pos (Tile.Construction.Passes.Delay.StructuralRoutePrefix.point _ i).1
          (Tile.Construction.Passes.Delay.StructuralRoutePrefix.point _ i).2.1
        (Tile.Construction.Passes.Delay.StructuralRoutePrefix.point _ i).2.2)) := by
  have hlen : i.val < ((SourcePiece.delayNew R dep).moves w.frame.turn).length := by
    simp [SourcePiece.moves]
  rw [writer_position w (.delayNew R dep) w.frame ⟨i.val, hlen⟩ hs rfl hi]
  simp [SourcePiece.moves]

theorem read_coord (L cv : Nat) (hc : cv < L) (b : Bool) :
    pos 0 (17 * (Tile.Construction.Passes.Delay.Transducer.phasePass (L - 1 - cv) : Int)) 0 +
        Position.translate (columnOrigin L (L - 1))
          (pos (44 + (if b then 0 else 2))
            (Tile.Construction.Passes.Delay.StructuralRouteGeometry.depositOffset
                (Tile.Construction.Passes.Delay.Transducer.phasePass (L - 1 - cv) % 32) + 1)
            0) =
      turnedLocal L (Position.translate (columnOrigin L cv)
        (Tile.Construction.Passes.Delay.Driver.readGuard b)) := by
  have h := arith (L - 1 - cv)
  have hcast : ((L - 1 - cv : Nat) : Int) = (L : Int) - 1 - cv := by omega
  rw [Tile.Construction.Passes.Fup.Links.columnOrigin_eq (by omega : L - 1 < L),
      Tile.Construction.Passes.Fup.Links.columnOrigin_eq hc]
  have hcast2 : ((L - 1 : Nat) : Int) = (L : Int) - 1 := by omega
  cases b <;> funext d <;> fin_cases d <;>
    simp
        [turnedLocal, pos, Position.translate,
        Tile.Construction.Passes.Delay.Driver.readGuard] <;> omega

theorem exit_coord (L cv : Nat) (hc : cv + 1 < L) :
    pos 0 (17 * (Tile.Construction.Passes.Delay.Transducer.phasePass (L - 2 - cv) : Int)) 0 +
        Position.translate (columnOrigin L (L - 1))
          (pos 46
            (Tile.Construction.Passes.Delay.StructuralRouteGeometry.depositOffset
                (Tile.Construction.Passes.Delay.Transducer.phasePass (L - 2 - cv) % 32) + 4)
            0) =
      turnedLocal L (Position.translate (columnOrigin L cv)
        (Tile.Construction.Passes.Delay.Driver.exitGuard false)) := by
  have h := arith (L - 2 - cv)
  have hcast : ((L - 2 - cv : Nat) : Int) = (L : Int) - 2 - cv := by omega
  rw [Tile.Construction.Passes.Fup.Links.columnOrigin_eq (by omega : L - 1 < L),
      Tile.Construction.Passes.Fup.Links.columnOrigin_eq (by omega : cv < L)]
  have hcast2 : ((L - 1 : Nat) : Int) = (L : Int) - 1 := by omega
  funext d
  fin_cases d <;>
    simp
        [turnedLocal, pos, Position.translate,
        Tile.Construction.Passes.Delay.Driver.exitGuard] <;> omega

theorem cap_coord (L : Nat) (hL : 2 ≤ L) :
    pos 0 (17 * (Tile.Construction.Passes.Delay.Transducer.phasePass 0 : Int)) 0 +
        Position.translate (columnOrigin L (L - 1))
          (pos 45 (Tile.Construction.Passes.Delay.StructuralRouteGeometry.depositOffset
              (Tile.Construction.Passes.Delay.Transducer.phasePass 0 % 32) - 28) 1) =
      turnedLocal L (Position.translate (columnOrigin L (L - 1)) (pos 31 1 1)) := by
  have h := arith 0
  rw [Tile.Construction.Passes.Fup.Links.columnOrigin_eq (by omega : L - 1 < L)]
  have hcast2 : ((L - 1 : Nat) : Int) = (L : Int) - 1 := by omega
  funext d
  fin_cases d <;> simp [turnedLocal, pos, Position.translate] <;> omega

theorem stop_coord (L : Nat) (hL : 2 ≤ L) :
    pos 0 (17 * (Tile.Construction.Passes.Delay.Transducer.phasePass (L - 1) : Int)) 0 +
        Position.translate (columnOrigin L (L - 1))
          (pos 52 (Tile.Construction.Passes.Delay.StructuralRouteGeometry.depositOffset
              (Tile.Construction.Passes.Delay.Transducer.phasePass (L - 1) % 32) + 4) 4) =
      turnedLocal L (pos (-1) 8 4) := by
  have h := arith (L - 1)
  rw [Tile.Construction.Passes.Fup.Links.columnOrigin_eq (by omega : L - 1 < L)]
  have hcast2 : ((L - 1 : Nat) : Int) = (L : Int) - 1 := by omega
  funext d
  fin_cases d <;> simp [turnedLocal, pos, Position.translate] <;> omega

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

/-- **Deposit cell writer.** Every cell of the deposit path of output `m` of an actual final
run is written by an actual completed deposit piece of the same run. -/
theorem deposit_cell_writer {raw : RawSkeleton history} {N : Nat} (T : Tower raw N)
    (p : history.NonseedOccurrence) (hp : history.rank p < N)
    (gate : Occurrence) (registered : (T.1 p hp).source = .outgoing gate)
    (run : DelayRun) (dep : ∃ phase bit first final, run.key = .deposit phase bit first final)
    (piece : gate.source = .delayNew run dep)
    (last : gate.index.val + 1 = (gate.source.moves gate.frame.turn).length)
    (hw : Stoppable run.original.bits)
    (hgen : run.generation = lastGeneration run.original.bits)
    (m : Nat) (hm : m < run.original.bits.length) (q :
        Tile.Construction.Passes.Fan.StructuralGuide.Pt)
    (hq : q ∈ Tile.Construction.Passes.Delay.DepositRepairGeometry.points
        (Tile.Construction.Passes.Delay.Transducer.phasePass m % 32)
      ((run.original.bits[run.original.bits.length - 1 - m]?).getD false)
      (decide (m = 0)) (decide (m = run.original.bits.length - 1))) :
    ∃ (a : history.NonseedOccurrence) (ha : history.rank a ≤ history.rank p) (writer : Occurrence),
      (T.1 a (lt_of_le_of_lt ha hp)).source = .outgoing writer ∧
      DelayWriter run writer.source ∧
      (∃ old : DelayRun, writer.source.context.kind = .delay old ∧ writer.frame = old.frame) ∧
      writer.position = run.entryFrame.place
        (pos 0 (17 * (Tile.Construction.Passes.Delay.Transducer.phasePass m : Int)) 0 +
          Position.translate (columnOrigin run.original.bits.length (run.original.bits.length - 1))
            (pos q.1 q.2.1 q.2.2)) := by
  have hk := deposit_key run hw m hm
  obtain ⟨Rg, hRg⟩ : ∃ Rg : DelayRun,
      Rg = ({ run with generation := Tile.Construction.Passes.Delay.Transducer.phasePass m } :
          DelayRun) := ⟨_, rfl⟩
  rw [← hRg] at hk
  have hle : Tile.Construction.Passes.Delay.Transducer.phasePass m ≤ run.generation := by
    rw [hgen]; unfold lastGeneration Tile.Construction.Passes.Delay.Transducer.phasePass; omega
  -- an actual completed deposit piece of generation `phasePass m`
  obtain ⟨a, ha, b, dep', hb, bs, bl⟩ : ∃ (a : history.NonseedOccurrence)
      (ha : history.rank a ≤ history.rank p) (b : Occurrence)
      (dep' : ∃ phase bit first final, Rg.key = .deposit phase bit first final),
      (T.1 a (lt_of_le_of_lt ha hp)).source = .outgoing b ∧ b.source = .delayNew Rg dep' ∧
      b.index.val + 1 = (b.source.moves b.frame.turn).length := by
    by_cases hlt : Tile.Construction.Passes.Delay.Transducer.phasePass m < run.generation
    · obtain ⟨a, ha, b, dep', hb, bs, bl⟩ := deposit_writer T p hp gate registered run
        (by rw [piece]; rfl) _ hlt _ _ _ _ (hRg ▸ hk)
      exact ⟨a, le_of_lt ha, b, hRg ▸ dep', hb, by rw [bs]; subst hRg; rfl, bl⟩
    · have e : Rg = run := by rw [hRg]; congr; omega
      subst e
      exact ⟨p, le_rfl, gate, dep, registered, piece, last⟩
  have hnp : Tile.Construction.Passes.Delay.DepositRepairStock.newPoints (depositParams Rg dep') =
      Tile.Construction.Passes.Delay.DepositRepairGeometry.points
          (Tile.Construction.Passes.Delay.Transducer.phasePass m % 32)
        ((run.original.bits[run.original.bits.length - 1 - m]?).getD false)
        (decide (m = 0)) (decide (m = run.original.bits.length - 1)) := by
    unfold Tile.Construction.Passes.Delay.DepositRepairStock.newPoints
    rw [show Tile.Construction.Passes.Delay.DepositRepairStock.key (depositParams Rg dep') =
        Rg.key from rfl, hk]
  rw [← hnp] at hq
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp hq
  have hlen : i.val < (b.source.moves b.frame.turn).length := by
    rw [bs]; simp [SourcePiece.moves]
  obtain ⟨a', ha', w, hw', ws, wf, wi⟩ :=
    piece_index_writer T _ a (lt_of_le_of_lt ha hp) rfl b hb (by rw [bs]; trivial) i.val
      (by omega)
  have hpos := deposit_position w Rg dep' (ws.trans bs) i wi
  have hkind : w.source.context.kind = .delay Rg := by rw [ws, bs]; rfl
  have hframe := Tile.Construction.Passes.Delay.StripWriters.gate_frame w Rg hkind
  refine ⟨a', le_trans ha' ha, w, hw', ?_, ⟨Rg, hkind, hframe⟩, ?_⟩
  · rw [ws, bs]
    subst hRg
    exact ⟨rfl, rfl, rfl, rfl, hle⟩
  · rw [hpos, hframe, gen_place]
    have hL : Rg.word.bits.length = run.original.bits.length := by
      rw [hRg]; exact Tile.Construction.Passes.Delay.Word.stageRow_length _ _
    have hE : Rg.entryFrame = run.entryFrame := by rw [hRg]
    have hG : Rg.generation = Tile.Construction.Passes.Delay.Transducer.phasePass m := by rw [hRg]
    rw [hL, hE, hG]
    congr 3
    simp only [Tile.Construction.Passes.Delay.StructuralRoutePrefix.point, List.get_eq_getElem]
        at hi ⊢
    rw [hi]

/-- **Final DELAY strip writers.** -/
theorem final_writers {raw : RawSkeleton history} {N : Nat} (T : Tower raw N)
    (p : history.NonseedOccurrence) (hp : history.rank p < N)
    (gate : Occurrence) (registered : (T.1 p hp).source = .outgoing gate)
    (run : DelayRun) (dep : ∃ phase bit first final, run.key = .deposit phase bit first final)
    (piece : gate.source = .delayNew run dep)
    (last : gate.index.val + 1 = (gate.source.moves gate.frame.turn).length)
    (context : RunContext) (frame : NativeFrame)
    (target : gate.source.handoff gate.frame = some (.outgoing context frame)) :
    FinalWriters T p hp run context frame := by
  obtain ⟨⟨phase, bit, first, hk⟩, hbits, rfl⟩ :=
    final_target gate run dep piece context frame target
  obtain ⟨hw, hg⟩ := Tile.Construction.Passes.Delay.Lineage.delay_run_ready T p hp gate registered
      run
    (by rw [piece]; rfl)
  have hgen := final_generation run hw hg hk
  have hL2 : 2 ≤ run.original.bits.length := hw.2
  have hlen : context.word.bits.length = run.original.bits.length := by rw [hbits]
  have writer := deposit_cell_writer T p hp gate registered run dep piece last hw hgen
  intro need member notParent
  rcases strip_cases context.word run.turnedFrame member with
    ⟨column, rfl | rfl⟩ | rfl | rfl | rfl
  · -- read: output `L-1-c`
    obtain ⟨cv, hcv⟩ : ∃ cv, column.val = cv := ⟨_, rfl⟩
    have hc : cv < run.original.bits.length := by rw [← hcv, ← hlen]; exact column.isLt
    have hm : run.original.bits.length - 1 - cv < run.original.bits.length := by omega
    have hidx : run.original.bits.length - 1 - (run.original.bits.length - 1 - cv) = cv := by
      omega
    have hbv : context.word.bits.get column =
        (run.original.bits[run.original.bits.length - 1 -
          (run.original.bits.length - 1 - cv)]?).getD false := by
      rw [hidx, List.getElem?_eq_getElem hc, Option.getD_some,
        Tile.Construction.Tower.PredCell.get_congr_list hbits column ⟨cv, hc⟩ hcv]
      rfl
    obtain ⟨a, ha, w, hw', allowed, wframe, wpos⟩ :=
      writer _ hm _ (read_cell _ _ _ _)
    refine ⟨a, ha, w, hw', allowed, wframe, ?_⟩
    rw [wpos]
    show _ = run.turnedFrame.place _
    rw [turned_place, hbv, hcv, hlen]
    exact congrArg run.entryFrame.place (read_coord _ cv hc _)
  · -- exit
    obtain ⟨cv, hcv⟩ : ∃ cv, column.val = cv := ⟨_, rfl⟩
    have hc : cv < run.original.bits.length := by rw [← hcv, ← hlen]; exact column.isLt
    show ∃ _ _ _, _ ∧ _ ∧ _ ∧ _ = run.turnedFrame.place _
    rw [turned_place, hcv, hlen]
    by_cases hfin : cv + 1 = run.original.bits.length
    · -- the final exit is the cap guard, written by output 0
      have hd : decide (cv + 1 = run.original.bits.length) = true := decide_eq_true hfin
      have hcv' : cv = run.original.bits.length - 1 := by omega
      rw [hd]
      have hq : ((45 : Int), Tile.Construction.Passes.Delay.StructuralRouteGeometry.depositOffset
          (Tile.Construction.Passes.Delay.Transducer.phasePass 0 % 32) - 28, (1 : Int)) ∈
          Tile.Construction.Passes.Delay.DepositRepairGeometry.points
              (Tile.Construction.Passes.Delay.Transducer.phasePass 0 % 32)
            ((run.original.bits[run.original.bits.length - 1 - 0]?).getD false)
            (decide (0 = 0)) (decide (0 = run.original.bits.length - 1)) := by
        have h0 : decide (0 = run.original.bits.length - 1) = false := decide_eq_false (by omega)
        rw [h0, show decide (0 = 0) = true from rfl]
        exact cap_cell _ _
      obtain ⟨a, ha, w, hw', allowed, wframe, wpos⟩ := writer 0 (by omega) _ hq
      refine ⟨a, ha, w, hw', allowed, wframe, ?_⟩
      rw [wpos, hcv']
      exact congrArg run.entryFrame.place (cap_coord _ hL2)
    · have hd : decide (cv + 1 = run.original.bits.length) = false := decide_eq_false hfin
      rw [hd]
      have hc1 : cv + 1 < run.original.bits.length := by omega
      have hq : ((46 : Int), Tile.Construction.Passes.Delay.StructuralRouteGeometry.depositOffset
          (Tile.Construction.Passes.Delay.Transducer.phasePass (run.original.bits.length - 2 - cv) %
              32) + 4, (0 : Int)) ∈
          Tile.Construction.Passes.Delay.DepositRepairGeometry.points
            (Tile.Construction.Passes.Delay.Transducer.phasePass
                (run.original.bits.length - 2 - cv) % 32)
            ((run.original.bits[run.original.bits.length - 1 -
              (run.original.bits.length - 2 - cv)]?).getD false)
            (decide (run.original.bits.length - 2 - cv = 0))
            (decide (run.original.bits.length - 2 - cv = run.original.bits.length - 1)) := by
        have h0 : decide (run.original.bits.length - 2 - cv = run.original.bits.length - 1) =
            false := decide_eq_false (by omega)
        rw [h0]
        exact exit_cell _ _ _
      obtain ⟨a, ha, w, hw', allowed, wframe, wpos⟩ := writer _ (by omega) _ hq
      refine ⟨a, ha, w, hw', allowed, wframe, ?_⟩
      rw [wpos]
      exact congrArg run.entryFrame.place (exit_coord _ cv hc1)
  · -- cap: written by output 0
    have hq : ((45 : Int), Tile.Construction.Passes.Delay.StructuralRouteGeometry.depositOffset
        (Tile.Construction.Passes.Delay.Transducer.phasePass 0 % 32) - 28, (1 : Int)) ∈
        Tile.Construction.Passes.Delay.DepositRepairGeometry.points
            (Tile.Construction.Passes.Delay.Transducer.phasePass 0 % 32)
          ((run.original.bits[run.original.bits.length - 1 - 0]?).getD false)
          (decide (0 = 0)) (decide (0 = run.original.bits.length - 1)) := by
      have h0 : decide (0 = run.original.bits.length - 1) = false := decide_eq_false (by omega)
      rw [h0, show decide (0 = 0) = true from rfl]
      exact cap_cell _ _
    obtain ⟨a, ha, w, hw', allowed, wframe, wpos⟩ := writer 0 (by omega) _ hq
    refine ⟨a, ha, w, hw', allowed, wframe, ?_⟩
    rw [wpos]
    show _ = run.turnedFrame.place _
    rw [turned_place, hlen]
    exact congrArg run.entryFrame.place (cap_coord _ hL2)
  · -- stop: written by output `L-1`, the gate's own deposit
    have hq : ((52 : Int), Tile.Construction.Passes.Delay.StructuralRouteGeometry.depositOffset
        (Tile.Construction.Passes.Delay.Transducer.phasePass (run.original.bits.length - 1) % 32) +
            4, (4 : Int)) ∈
        Tile.Construction.Passes.Delay.DepositRepairGeometry.points
          (Tile.Construction.Passes.Delay.Transducer.phasePass (run.original.bits.length - 1) % 32)
          ((run.original.bits[run.original.bits.length - 1 -
            (run.original.bits.length - 1)]?).getD false)
          (decide (run.original.bits.length - 1 = 0))
          (decide (run.original.bits.length - 1 = run.original.bits.length - 1)) := by
      have h0 : decide (run.original.bits.length - 1 = 0) = false := decide_eq_false (by omega)
      rw [h0, show decide (run.original.bits.length - 1 = run.original.bits.length - 1) = true from
        decide_eq_true rfl]
      exact stop_cell _ _
    obtain ⟨a, ha, w, hw', allowed, wframe, wpos⟩ := writer _ (by omega) _ hq
    refine ⟨a, ha, w, hw', allowed, wframe, ?_⟩
    rw [wpos]
    show _ = run.turnedFrame.place _
    rw [turned_place]
    exact congrArg run.entryFrame.place (stop_coord _ hL2)
  · exact (notParent rfl).elim

/-- **The final DELAY recipe.** -/
theorem final_cover {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) (c : history.NonseedOccurrence) (hc : history.rank c = N)
    (p : history.NonseedOccurrence) (hp : history.rank p < history.rank c)
    (gate : Occurrence) (registered : (prevOf T c hc p hp).source = .outgoing gate)
    (run : DelayRun) (dep : ∃ phase bit first final, run.key = .deposit phase bit first final)
    (piece : gate.source = .delayNew run dep)
    (context : RunContext) (frame : NativeFrame)
    (target : gate.source.handoff gate.frame = some (.outgoing context frame))
    (last : gate.index.val + 1 = (gate.source.moves gate.frame.turn).length)
    (a : history.NonseedOccurrence) (ha : history.rank a < history.rank c) (writer : Occurrence)
    (hw : (prevOf T c hc a ha).source = .outgoing writer)
    (allowed : DelayWriter run writer.source)
    (writerFrame : ∃ old : DelayRun, writer.source.context.kind = .delay old ∧
      writer.frame = old.frame)
    (need : Need) (site : writer.position = need.position) :
    Nonempty (SourceCover (prevOf T c hc) (.outgoing context frame) need) := by
  refine ⟨{
    recipe := .delayFinal context frame need gate writer run dep piece target last allowed
      writerFrame site
    writer := ?_
    auxiliary := ?_ }⟩
  · intro source equal
    have same : (AuthSource.outgoing writer : AuthSource code hcode hseed) = source :=
      Option.some.inj equal
    exact ⟨a, ha, hw.trans same⟩
  · intro source member
    simp only [Recipe.auxiliary, List.mem_singleton] at member
    subst source
    exact ⟨p, hp, registered⟩

/-- **DELAY-final entry cover.** -/
theorem delay_final_entry_cover {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) (c : history.NonseedOccurrence) (hc : history.rank c = N)
    (reg : AuthRegistration history c) (hedge : EdgeData (raw := raw) (prevOf T c hc) reg)
    (after : Occurrence) (hreg : reg.source = .outgoing after) (entry : IsEntry reg.source)
    (p : history.NonseedOccurrence) (hp : history.rank p < history.rank c)
    (gate : Occurrence) (registered : (prevOf T c hc p hp).source = .outgoing gate)
    (run : DelayRun) (dep : ∃ phase bit first final, run.key = .deposit phase bit first final)
    (piece : gate.source = .delayNew run dep)
    (target : gate.source.handoff gate.frame = some (.outgoing after.source.context after.frame))
    (last : gate.index.val + 1 = (gate.source.moves gate.frame.turn).length)
    (i : Fin (needs hcode hseed (.outgoing after.source.context after.frame)).length) :
    Nonempty (SourceCover (prevOf T c hc) (.outgoing after.source.context after.frame)
      ((needs hcode hseed (.outgoing after.source.context after.frame)).get i)) := by
  by_cases parent : ((needs hcode hseed (.outgoing after.source.context after.frame)).get i).kind =
      .parent
  · exact Tile.Construction.Passes.Out.OutgoingParentCover.outgoing_parent_branch (prevOf T c hc)
      reg hedge after hreg
      entry i parent
  · have member : (needs hcode hseed (.outgoing after.source.context after.frame)).get i ∈
        strip after.source.context.word after.frame := by
      have h := List.get_mem (needs hcode hseed (.outgoing after.source.context after.frame)) i
      simpa only [needs] using h
    obtain ⟨a, ha, writer, hw, allowed, writerFrame, site⟩ :=
      final_writers T p (hc ▸ hp) gate registered run dep piece last _ _ target _ member parent
    exact final_cover T c hc p hp gate registered run dep piece _ _ target last a
      (lt_of_le_of_lt ha hp) writer hw allowed writerFrame _ site

end Tile.Construction.Passes.Delay.FinalStripWriters



end

-- source: Tile.Construction.Passes.Out.OutgoingEntryCover
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Out.OutgoingEntryCover

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Checker.TreeStock (pos)

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

open Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

open Tile.Construction.Passes.Cbp.MaterialStep

open Tile.Construction.Passes.Out.OutgoingStripCover

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

/-- **Same-pass strip writers of every ordinary handoff gate.** -/
theorem gate_strip_writers {raw : RawSkeleton history} {N : Nat} (T : Tower raw N)
    (p : history.NonseedOccurrence) (hp : history.rank p < N)
    (gate : Occurrence) (registered : (T.1 p hp).source = .outgoing gate)
    (last : gate.index.val + 1 = (gate.source.moves gate.frame.turn).length)
    (context : RunContext) (frame : NativeFrame)
    (target : gate.source.handoff gate.frame = some (.outgoing context frame))
    (notFinal : ∀ (run : DelayRun) (dep : ∃ phase bit first final,
      run.key = .deposit phase bit first final), gate.source ≠ .delayNew run dep) :
    StripWriters T p hp gate context frame := by
  cases hs : gate.source with
  | bterm word side odd exit =>
    exact Tile.Construction.Passes.Out.StripWriters.bterm_strip_writers T p hp gate registered word
        side odd exit hs
      last context frame target
  | lift1 word parity key live =>
    exact Tile.Construction.Passes.Lift.CopyStripWriters.lift_strip_writers T p hp gate registered
        word parity key
      live hs last context frame target
  | copy word parity pass mode =>
    exact Tile.Construction.Passes.Lift.CopyStripWriters.copy_strip_writers T p hp gate registered
        word parity pass
      mode hs last context frame target
  | travelRoute word parity mode key live =>
    exact Tile.Construction.Travel.StripWriters.travel_strip_writers T p hp gate registered word
        parity mode
      key live hs last context frame target
  | delayIdle run phase key =>
    exact Tile.Construction.Passes.Delay.StripWriters.idle_strip_writers T p hp gate registered run
        phase key hs
      last context frame target
  | delayTail run deposit continuing =>
    exact Tile.Construction.Passes.Delay.StripWriters.tail_strip_writers T p hp gate registered run
        deposit
      continuing hs last context frame target
  | delayNew run deposit => exact (notFinal run deposit hs).elim
  | tdmRoute word pass mode parity =>
    exact Tile.Construction.Passes.Tdm.StripWriters.tdm_strip_writers T p hp gate registered word
        pass mode parity
      hs last context frame target
  | tdnRoute word pass parity =>
    exact Tile.Construction.Passes.Tdn.StripWriters.tdn_strip_writers T p hp gate registered word
        pass parity hs
      last context frame target
  | outStation | outExtra | travelStation | delayStation | tdmStation | tdnStation =>
    rw [hs] at target
    simp [SourcePiece.handoff] at target

/-- **Outgoing entry cover.** -/
theorem outgoing_entry_cover_proof {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) (c : history.NonseedOccurrence) (hc : history.rank c = N)
    (reg : AuthRegistration history c) (hedge : EdgeData (raw := raw) (prevOf T c hc) reg)
    (after : Occurrence) (hreg : reg.source = .outgoing after) (entry : IsEntry reg.source)
    (i : Fin (needs hcode hseed (.outgoing after.source.context after.frame)).length) :
    Nonempty (SourceCover (prevOf T c hc) (.outgoing after.source.context after.frame)
      ((needs hcode hseed (.outgoing after.source.context after.frame)).get i)) := by
  by_cases parent : ((needs hcode hseed (.outgoing after.source.context after.frame)).get i).kind =
      .parent
  · exact Tile.Construction.Passes.Out.OutgoingParentCover.outgoing_parent_branch (prevOf T c hc)
      reg hedge after hreg
      entry i parent
  rcases Tile.Construction.Passes.Fan.OutgoingExitCapCover.outgoing_actual_parent (prevOf T c hc)
      reg hedge after
      hreg with ⟨a, ha, before, hb, successor⟩ | ⟨g, hg, gate, hgate, successor⟩
  · have entry' : IsEntry (code := code) (hcode := hcode) (hseed := hseed)
        (AuthSource.outgoing after) := hreg ▸ entry
    obtain ⟨target, last⟩ := Tile.Construction.Passes.Out.OutgoingParentCover.outgoing_entry_handoff
        entry' successor
    by_cases final : ∃ (run : DelayRun) (dep : ∃ phase bit first final,
        run.key = .deposit phase bit first final), before.source = .delayNew run dep
    · obtain ⟨run, dep, hs⟩ := final
      exact Tile.Construction.Passes.Delay.FinalStripWriters.delay_final_entry_cover T c hc reg
          hedge after hreg entry
        a ha before hb run dep hs target last i
    · have notFinal : ∀ (run : DelayRun) (dep : ∃ phase bit first final,
          run.key = .deposit phase bit first final), before.source ≠ .delayNew run dep :=
        fun run dep h => final ⟨run, dep, h⟩
      exact ordinary_entry_cover T c hc reg hedge after hreg entry a ha before hb target last
        (gate_strip_writers T a (hc ▸ ha) before hb last _ _ target notFinal) i
  · exact Tile.Construction.Passes.Fan.OutReadStopCover.fan_nonparent_cover T c hc after g hg gate
      hgate successor _
      (List.get_mem _ i) parent

end Tile.Construction.Passes.Out.OutgoingEntryCover



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Passes in
open Tile.Construction.Passes.Out in
open Tile.Construction.Passes.Out.OutgoingEntryCover in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Simulation in
open Tile.Checker.TreeStock (pos) in
open Tile.Construction.Tower.History in
open Tile.Construction.Prefix.Source in
open Tile.Construction.Tower.BirthChain in
open Tile.Construction.Tower.BirthStep in
open Tile.Construction.Passes.Out.OutgoingSource in
open Tile.Construction.Passes.Cbp.Adm0 in
open Tile.Construction.Passes.Cbp.Adm0.SourceMaterial in
open Tile.Construction.Passes.Cbp.MaterialStep in
open Tile.Construction.Passes.Out.OutgoingStripCover in
theorem solution :
    ∀ {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1} {finish : (simulator code hcode hseed).State} {history : SourceHistory code hcode hseed finish} {raw : RawSkeleton history} {N : Nat}
    (T : Tower raw N) (c : history.NonseedOccurrence) (hc : history.rank c = N)
    (reg : AuthRegistration history c) (hedge : EdgeData (raw := raw) (prevOf T c hc) reg)
    (after : Occurrence) (hreg : reg.source = .outgoing after) (entry : IsEntry reg.source)
    (i : Fin (needs hcode hseed (.outgoing after.source.context after.frame)).length),
    Nonempty (SourceCover (prevOf T c hc) (.outgoing after.source.context after.frame)
      ((needs hcode hseed (.outgoing after.source.context after.frame)).get i)) :=
  @Tile.Construction.Passes.Out.OutgoingEntryCover.outgoing_entry_cover_proof
end
