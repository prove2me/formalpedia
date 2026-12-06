-- Prove2me | solution 1 for PvsNP.NativePrefixTransport.one_way_prefix_split_exact
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-06T07:15:43.082602+00:00
-- url     : https://prove2.me/submissions/c39f54f2-1b21-40d7-8991-a355784773c4

import Mathlib
import Definitions.hex_0f.hex_28.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Universal_Basic

set_option autoImplicit false

namespace PvsNP.NativePrefixTransport

open Turing.MultiTapeTM.Universal

def shift (count : ℕ) (cfg : SCfg) : SCfg :=
  {cfg with inputPos := count + cfg.inputPos}

def shiftOutput (count : ℕ) (snapshot : SCfg × List ℕ) : SCfg × List ℕ :=
  (shift count snapshot.1, snapshot.2)

theorem read_prefixed (front raw : List ℕ) (pos : ℕ) (positive : 0 < pos) :
    inputSymbol (front ++ raw) (front.length + pos) = inputSymbol raw pos := by
  have offset : front.length + pos - 1 = front.length + (pos - 1) := by omega
  simp [inputSymbol, positive.ne', offset, List.drop_append]

theorem read_before_suffix (front raw : List ℕ) (pos : ℕ) (before : pos ≤ front.length) :
    inputSymbol (front ++ raw) pos = inputSymbol front pos := by
  by_cases origin : pos = 0
  · simp [inputSymbol, origin]
  have drops : pos - 1 ≤ front.length := by omega
  have nonempty : front.drop (pos-1) ≠ [] := by
    rw [ne_eq, List.drop_eq_nil_iff]
    omega
  simp only [inputSymbol, origin, if_false, List.drop_append_of_le_length drops, List.head?_append]
  cases remaining : front.drop (pos-1) with
  | nil => exact (nonempty remaining).elim
  | cons sym tail => rfl

private theorem move_shift (count pos : ℕ) (read : Option ℕ) (motion : SignType)
    (positive : 0 < pos) (forward : motion ≠ .neg) :
    moveInput (count+pos) read motion = count + moveInput pos read motion := by
  cases motion with
  | zero => rfl
  | neg => exact (forward rfl).elim
  | pos =>
    have shifted : count + pos ≠ 0 := by omega
    simp only [moveInput, positive.ne', shifted, false_or]
    split <;> omega

private def applyFound (pos : ℕ) (tapes : List Tape) (read : Option ℕ)
    (located : Option (Key × Act)) : SCfg × Option ℕ :=
  match located with
  | none => (⟨none, pos, tapes⟩, none)
  | some row =>
    (⟨row.2.state, moveInput pos read row.2.inputTape, applyTapes tapes row.2.workTapes⟩, row.2.output)

private theorem stepWith_shift (d : Desc) (count : ℕ) (cfg : SCfg) (read : Option ℕ)
    (positive : 0 < cfg.inputPos) (forward : ∀ row ∈ d.table, row.2.inputTape ≠ .neg) :
    stepWith d (shift count cfg) read =
      (shift count (stepWith d cfg read).1, (stepWith d cfg read).2) := by
  obtain ⟨control, pos, tapes⟩ := cfg
  cases control with
  | none => rfl
  | some q =>
    change 0 < pos at positive
    let key : Key := ⟨q, read, tapes.map Tape.read⟩
    let located := d.table.find? (·.1 = key)
    change applyFound (count+pos) tapes read located =
      (shift count (applyFound pos tapes read located).1, (applyFound pos tapes read located).2)
    cases found : located with
    | none => rfl
    | some row =>
      have hit : d.table.find? (·.1 = key) = some row := found
      have direction := forward row (List.mem_of_find?_eq_some hit)
      simp only [applyFound, shift, move_shift count pos read row.2.inputTape positive direction]

theorem step_shift (d : Desc) (front raw : List ℕ) (cfg : SCfg)
    (positive : 0 < cfg.inputPos) (forward : ∀ row ∈ d.table, row.2.inputTape ≠ .neg) :
    step d (front ++ raw) (shift front.length cfg) =
      (shift front.length (step d raw cfg).1, (step d raw cfg).2) := by
  rw [step_eq_stepWith d (front ++ raw), step_eq_stepWith d raw]
  change stepWith d (shift front.length cfg) (inputSymbol (front ++ raw) (front.length+cfg.inputPos)) = _
  rw [read_prefixed _ _ _ positive]
  exact stepWith_shift d _ _ _ positive forward

private theorem step_stays_positive (d : Desc) (raw : List ℕ) (cfg : SCfg)
    (positive : 0 < cfg.inputPos) (forward : ∀ row ∈ d.table, row.2.inputTape ≠ .neg) :
    0 < (step d raw cfg).1.inputPos := by
  rw [step_eq_stepWith]
  unfold stepWith
  split
  · exact positive
  · split
    · exact positive
    · rename_i row found
      have good := forward row (List.mem_of_find?_eq_some found)
      change 0 < moveInput cfg.inputPos (inputSymbol raw cfg.inputPos) row.2.inputTape
      cases direction : row.2.inputTape with
      | zero => exact positive
      | neg => exact (good direction).elim
      | pos => simp only [moveInput]; split <;> omega

/-- Once a one-way machine is at the suffix, appending the erased prefix back
only shifts its input head. Every work tape, output and elapsed tick agrees. -/
theorem iterate_shift (d : Desc) (front raw : List ℕ) (snapshot : SCfg × List ℕ)
    (positive : 0 < snapshot.1.inputPos) (forward : ∀ row ∈ d.table, row.2.inputTape ≠ .neg)
    (ticks : ℕ) :
    (stepOut d (front ++ raw))^[ticks] (shiftOutput front.length snapshot) =
      shiftOutput front.length ((stepOut d raw)^[ticks] snapshot) := by
  induction ticks generalizing snapshot with
  | zero => rfl
  | succ ticks previous =>
    have one : stepOut d (front ++ raw) (shiftOutput front.length snapshot) =
        shiftOutput front.length (stepOut d raw snapshot) := by
      unfold stepOut shiftOutput
      rw [step_shift d front raw snapshot.1 positive forward]
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, one]
    exact previous _ (step_stays_positive d raw snapshot.1 positive forward)

/-- The run on the front alone agrees until the first attempted read strictly
to its right. The hypothesis permits visits to the left blank. -/
theorem replay_until_suffix (d : Desc) (front raw : List ℕ) (snapshot : SCfg × List ℕ)
    (ticks : ℕ) (inside : ∀ t < ticks,
      ((stepOut d front)^[t] snapshot).1.inputPos ≤ front.length) :
    (stepOut d (front ++ raw))^[ticks] snapshot = (stepOut d front)^[ticks] snapshot := by
  induction ticks with
  | zero => rfl
  | succ ticks previous =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      previous (fun t ht => inside t (Nat.lt_succ_of_lt ht))]
    let now := (stepOut d front)^[ticks] snapshot
    have instep : step d (front ++ raw) now.1 = step d front now.1 := by
      rw [step_eq_stepWith d (front ++ raw), step_eq_stepWith d front,
        read_before_suffix front raw _ (inside ticks (Nat.lt_succ_self _))]
    change stepOut d (front ++ raw) now = stepOut d front now
    unfold stepOut
    rw [instep]

/-- Cache a run at its first move into the suffix. Resetting only its physical
input head gives an exact continuation on the suffix alone. -/
theorem prefixed_run_split (d : Desc) (front raw : List ℕ) (ticks : ℕ)
    (forward : ∀ row ∈ d.table, row.2.inputTape ≠ .neg)
    (inside : ∀ t < ticks,
      ((stepOut d front)^[t] (init d, [])).1.inputPos ≤ front.length)
    (arrives : ((stepOut d front)^[ticks] (init d, [])).1.inputPos = front.length+1) :
    let cached := (stepOut d front)^[ticks] (init d, [])
    let reset : SCfg × List ℕ := ({cached.1 with inputPos := 1}, cached.2)
    ∀ extra : ℕ,
      (stepOut d (front ++ raw))^[extra+ticks] (init d, []) =
        shiftOutput front.length ((stepOut d raw)^[extra] reset) := by
  let cached := (stepOut d front)^[ticks] (init d, [])
  let reset : SCfg × List ℕ := ({cached.1 with inputPos := 1}, cached.2)
  change cached.1.inputPos = front.length+1 at arrives
  have restored : shiftOutput front.length reset = cached := by
    change ({cached.1 with inputPos := front.length+1}, cached.2) = cached
    rw [← arrives]
  change ∀ extra : ℕ, (stepOut d (front ++ raw))^[extra+ticks] (init d, []) =
    shiftOutput front.length ((stepOut d raw)^[extra] reset)
  intro extra
  rw [Function.iterate_add_apply, replay_until_suffix d front raw (init d, []) ticks inside]
  change (stepOut d (front ++ raw))^[extra] cached =
    shiftOutput front.length ((stepOut d raw)^[extra] reset)
  simpa only [restored] using iterate_shift d front raw reset Nat.zero_lt_one forward extra

end PvsNP.NativePrefixTransport


open Turing.MultiTapeTM.Universal

theorem solution (d : Desc) (front raw : List ℕ) (ticks : ℕ)
    (forward : ∀ row ∈ d.table, row.2.inputTape ≠ .neg)
    (inside : ∀ t < ticks,
      ((stepOut d front)^[t] (init d, [])).1.inputPos ≤ front.length)
    (arrives : ((stepOut d front)^[ticks] (init d, [])).1.inputPos = front.length+1) :
    let cached := (stepOut d front)^[ticks] (init d, [])
    let reset : SCfg × List ℕ := ({cached.1 with inputPos := 1}, cached.2)
    ∀ extra : ℕ,
      let post := (stepOut d raw)^[extra] reset
      (stepOut d (front ++ raw))^[extra+ticks] (init d, []) =
        ({post.1 with inputPos := front.length+post.1.inputPos}, post.2) := PvsNP.NativePrefixTransport.prefixed_run_split d front raw ticks forward inside arrives

#print axioms solution
