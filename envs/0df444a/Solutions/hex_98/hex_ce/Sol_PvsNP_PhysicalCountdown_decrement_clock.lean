-- Prove2me | solution 1 for PvsNP.PhysicalCountdown.decrement_clock
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-11-28T00:56:54.635426+00:00
-- url     : https://prove2.me/submissions/5bbdfb45-8847-4494-862e-d0651f315f6f

import Definitions.hex_61.hex_7c.Def_PhysicalBinaryCountdownClock
import Mathlib.Logic.Function.Iterate
import Lean.Elab.Tactic.Omega

set_option autoImplicit false
open PvsNP.PhysicalCountdown

namespace PvsNP.PhysicalCountdown

private theorem raised_zero (tape : ℕ → Bool × Bool) : raised tape 0 = tape := by
  funext i
  simp [raised]

private theorem raise_next (tape : ℕ → Bool × Bool) (width : ℕ) :
    Function.update (raised tape width) width (true, false) = raised tape (width + 1) := by
  funext i
  by_cases same : i = width
  · subst i
    simp [raised]
  · have before : i < width + 1 ↔ i < width := by omega
    simp [raised, Function.update_of_ne same, before]

private theorem seek_prefix (tape : ℕ → Bool × Bool) (input j count : ℕ)
    (zeroes : ∀ i < j, tape i = (false, false)) (inside : count ≤ j) :
    tick^[count] ⟨0, input, tape, .seek⟩ =
      ⟨count, input + count, raised tape count, .seek⟩ := by
  induction count with
  | zero => simp [raised_zero]
  | succ count ih =>
    have before : count < j := by omega
    rw [Function.iterate_succ_apply', ih (Nat.le_of_lt before)]
    have read : raised tape count count = (false, false) := by simp [raised, zeroes count before]
    simp [tick, read, Nat.add_assoc, raise_next]

private theorem return_to_origin (head input : ℕ) (tape : ℕ → Bool × Bool) (mark : Bool) :
    tick^[head + 1] ⟨head, input, tape, .back mark⟩ =
      ⟨0, input + (head + 1), markCell tape head mark, .seek⟩ := by
  induction head generalizing input tape mark with
  | zero => simp [tick]
  | succ head ih =>
    rw [Function.iterate_succ_apply]
    simp only [tick, Nat.succ_ne_zero, if_false, Nat.add_one_sub_one]
    rw [ih]
    simp [markCell, Nat.add_assoc, Nat.add_left_comm]

/-- A decrement with j low zero bits raises those bits, clears the first
one, returns to the origin and advances the input exactly 2*j+1 times. -/
theorem decrement_clock (tape : ℕ → Bool × Bool) (input j : ℕ) (highest : Bool)
    (zeroes : ∀ i < j, tape i = (false, false)) (first : tape j = (true, highest)) :
    let cleared := Function.update (raised tape j) j (false, false)
    tick^[2 * j + 1] ⟨0, input, tape, .seek⟩ =
      if j = 0 then
        ⟨0, input + (2 * j + 1), cleared, if highest then .done else .seek⟩
      else
        ⟨0, input + (2 * j + 1), markCell cleared (j - 1) highest, .seek⟩ := by
  cases j with
  | zero => simp [tick, raised_zero, first]
  | succ j =>
    have split : 2 * (j + 1) + 1 = (j + 1) + ((j + 1) + 1) := by omega
    have leftStep :
        tick ⟨j + 1, input + (j + 1), raised tape (j + 1), .seek⟩ =
          ⟨j, input + (j + 1) + 1, Function.update (raised tape (j + 1)) (j + 1) (false, false),
            .back highest⟩ := by
      simp [tick, raised, first]
    have cleared :
        tick^[(j + 1) + 1] ⟨0, input, tape, .seek⟩ =
          ⟨j, input + (j + 1) + 1, Function.update (raised tape (j + 1)) (j + 1) (false, false),
            .back highest⟩ := by
      rw [Function.iterate_succ_apply',
        seek_prefix tape input (j + 1) (j + 1) zeroes (Nat.le_refl _), leftStep]
    rw [split, Function.iterate_add_apply, cleared, return_to_origin]
    simp [Nat.add_assoc, Nat.add_left_comm]

end PvsNP.PhysicalCountdown

theorem solution (tape : ℕ → Bool × Bool) (input j : ℕ) (highest : Bool)
    (zeroes : ∀ i < j, tape i = (false, false)) (first : tape j = (true, highest)) :
    let cleared := Function.update (raised tape j) j (false, false)
    tick^[2 * j + 1] ⟨0, input, tape, .seek⟩ =
      if j = 0 then
        ⟨0, input + (2 * j + 1), cleared, if highest then .done else .seek⟩
      else
        ⟨0, input + (2 * j + 1), markCell cleared (j - 1) highest, .seek⟩ := PvsNP.PhysicalCountdown.decrement_clock tape input j highest zeroes first
