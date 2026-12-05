-- Prove2me | solution 1 for PvsNP.read_after_no_write_signed_marker_moves
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-05T02:09:06.432058+00:00
-- url     : https://prove2.me/submissions/ed7478fd-ac86-4f62-8b51-16b62ab12321

import Mathlib
import Definitions.hex_0f.hex_28.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Universal_Basic

set_option autoImplicit false

namespace PvsNP.SignedMarkerTape

open Turing.MultiTapeTM.Universal

/-- The zipper agrees with a total tape extending the stored lists by blanks. -/
def Agrees (contents : ℤ → Option ℕ) (tape : Turing.MultiTapeTM.Universal.Tape) : Prop :=
  (∀ i : ℕ, tape.left[i]?.getD none = contents (tape.head - ((i : ℤ) + 1))) ∧
  (∀ i : ℕ, tape.right[i]?.getD none = contents (tape.head + (i : ℤ)))

theorem headD_eq_getD (xs : List (Option ℕ)) :
    xs.headD none = xs[0]?.getD none := by
  cases xs <;> rfl

theorem read_agrees {contents : ℤ → Option ℕ} {tape : Tape}
    (h : Agrees contents tape) : tape.read = contents tape.head := by
  simpa only [Tape.read, headD_eq_getD, Nat.cast_zero, add_zero] using h.2 0

theorem move_agrees {contents : ℤ → Option ℕ} {tape : Tape}
    (h : Agrees contents tape) (direction : SignType) :
    Agrees contents (tape.move direction) := by
  rcases h with ⟨left, right⟩
  cases direction with
  | zero =>
      exact ⟨left, right⟩
  | pos =>
      constructor
      · intro i
        cases i with
        | zero =>
            change tape.read = contents (tape.head + 1 - (0 + 1))
            simpa only [zero_add, add_sub_cancel_right] using read_agrees ⟨left, right⟩
        | succ i =>
            simp only [Tape.move, List.getElem?_cons_succ, Nat.cast_succ]
            rw [left]
            congr 1
            omega
      · intro i
        simp only [Tape.move, List.getElem?_tail]
        rw [right]
        congr 1
        push_cast
        omega
  | neg =>
      constructor
      · intro i
        simp only [Tape.move, List.getElem?_tail]
        rw [left]
        congr 1
        push_cast
        omega
      · intro i
        cases i with
        | zero =>
            change tape.left.headD none = contents (tape.head - 1 + 0)
            simpa only [headD_eq_getD, Nat.cast_zero, zero_add, add_zero] using left 0
        | succ i =>
            simp only [Tape.move, List.getElem?_cons_succ, Nat.cast_succ]
            rw [right]
            congr 1
            omega

def markerContents (marker : ℕ) (position : ℤ) : Option ℕ :=
  if position = 0 then some marker else none

theorem initial_agrees (marker : ℕ) :
    Agrees (markerContents marker) (⟨0, [], [some marker]⟩ : Turing.MultiTapeTM.Universal.Tape) := by
  constructor
  · intro i
    simp [markerContents]
    omega
  · intro i
    cases i with
    | zero => simp [markerContents]
    | succ i =>
        simp [markerContents]
        omega

theorem blank_iff_signed_nonzero {marker : ℕ} {tape : Tape}
    (h : Agrees (markerContents marker) tape) : tape.read = none ↔ tape.head ≠ 0 := by
  rw [read_agrees h]
  by_cases origin : tape.head = 0 <;> simp [markerContents, origin]

theorem marker_iff_signed_zero {marker : ℕ} {tape : Tape}
    (h : Agrees (markerContents marker) tape) : tape.read = some marker ↔ tape.head = 0 := by
  rw [read_agrees h]
  by_cases origin : tape.head = 0 <;> simp [markerContents, origin]

theorem no_write_run_agrees (marker : ℕ) (moves : List SignType) :
    Agrees (markerContents marker)
      (moves.foldl (fun tape direction => tape.apply (none, direction)) ⟨0, [], [some marker]⟩) := by
  suffices ∀ (tape : Turing.MultiTapeTM.Universal.Tape), Agrees (markerContents marker) tape →
      Agrees (markerContents marker)
        (moves.foldl (fun tape direction => tape.apply (none, direction)) tape) by
    exact this _ (initial_agrees marker)
  induction moves with
  | nil => exact fun _ h => h
  | cons direction tail ih =>
      exact fun tape h => ih _ (move_agrees h direction)

theorem no_write_signed_marker_read (marker : ℕ) (moves : List SignType) :
    let tape := moves.foldl
      (fun tape direction => tape.apply (none, direction)) (⟨0, [], [some marker]⟩ : Turing.MultiTapeTM.Universal.Tape)
    tape.read = if tape.head = 0 then some marker else none := by
  exact read_agrees (no_write_run_agrees marker moves)

theorem no_write_read_of_modular_inverse {K : Type*} [Field K] (marker : ℕ)
    (moves : List SignType) (inverse : K) :
    let tape := moves.foldl
      (fun tape direction => tape.apply (none, direction)) (⟨0, [], [some marker]⟩ : Turing.MultiTapeTM.Universal.Tape)
    (tape.head : K) * inverse = 1 → tape.read = none := by
  dsimp only
  intro product
  apply (blank_iff_signed_nonzero (no_write_run_agrees marker moves)).2
  intro zero
  simp [zero] at product

end PvsNP.SignedMarkerTape

theorem solution (marker : ℕ) (moves : List SignType) :
    let tape := moves.foldl
      (fun tape direction => tape.apply (none, direction)) (⟨0, [], [some marker]⟩ : Turing.MultiTapeTM.Universal.Tape)
    tape.read = if tape.head = 0 then some marker else none := by
  exact PvsNP.SignedMarkerTape.no_write_signed_marker_read marker moves
