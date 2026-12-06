-- Prove2me | solution 1 for PvsNP.rule224_exact_readout_from_double_zero_prefix
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-05T21:24:23.85982+00:00
-- url     : https://prove2.me/submissions/614ae3f6-0c3f-49b5-a04a-66f21b7c1c01

import Mathlib

set_option autoImplicit false

namespace PvsNP.MonotoneRule224

/-- Starting at the named site, visit n+1 occupied sites using forward jumps of size 1 or 2. -/
def HasPath (row : ℤ → Prop) : ℕ → ℤ → Prop
  | 0, i => row i
  | n+1, i => row i ∧ (HasPath row n (i+1) ∨ HasPath row n (i+2))

theorem path_start {row : ℤ → Prop} {n : ℕ} {i : ℤ} (p : HasPath row n i) :
    row i := by
  cases n with
  | zero => exact p
  | succ n => exact p.1

theorem path_prefix {row : ℤ → Prop} {n : ℕ} {i : ℤ} (p : HasPath row (n+1) i) :
    HasPath row n i := by
  induction n generalizing i with
  | zero => exact p.1
  | succ n ih => exact ⟨p.1, p.2.imp ih ih⟩

/-- Rule 224 expressed in a frame that shifts one site to the right per tick. -/
def movingRun (row : ℤ → Prop) : ℕ → ℤ → Prop
  | 0, i => row i
  | n+1, i => movingRun row n i ∧ (movingRun row n (i+1) ∨ movingRun row n (i+2))

theorem movingRun_iff_path (row : ℤ → Prop) (n : ℕ) (i : ℤ) :
    movingRun row n i ↔ HasPath row n i := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [movingRun, HasPath, ih, ih, ih]
    constructor
    · exact fun p => ⟨path_start p.1, p.2⟩
    · exact fun p => ⟨path_prefix p, p.2⟩

def run (row : ℤ → Prop) : ℕ → ℤ → Prop
  | 0, i => row i
  | n+1, i => run row n (i-1) ∧ (run row n i ∨ run row n (i+1))

theorem run_iff_movingRun (row : ℤ → Prop) (n : ℕ) (i : ℤ) :
    run row n i ↔ movingRun row n (i - (n : ℤ)) := by
  induction n generalizing i with
  | zero => simp [run, movingRun]
  | succ n ih =>
    rw [run, movingRun, ih, ih, ih]
    have left : i - 1 - (n : ℤ) = i - ((n+1 : ℕ) : ℤ) := by omega
    have center : i - (n : ℤ) = i - ((n+1 : ℕ) : ℤ) + 1 := by omega
    have right : i + 1 - (n : ℤ) = i - ((n+1 : ℕ) : ℤ) + 2 := by omega
    rw [left, center, right]

/-- The endpoint is occupied precisely when a path of seed ones starts at the shifted address. -/
theorem run_iff_path (row : ℤ → Prop) (n : ℕ) (i : ℤ) :
    run row n i ↔ HasPath row n (i - (n : ℤ)) :=
  (run_iff_movingRun row n i).trans (movingRun_iff_path row n _)

/-- A first forward jump of length one is always optimal when that next site is occupied. -/
theorem path_greedy_one {row : ℤ → Prop} (n : ℕ) (i : ℤ)
    (here : row i) (next : row (i+1)) :
    HasPath row (n+1) i ↔ HasPath row n (i+1) := by
  constructor
  · intro p
    rcases p.2 with one | two
    · exact one
    · cases n with
      | zero => exact next
      | succ n => exact ⟨next, Or.inl (by simpa only [show i+1+1 = i+2 by omega] using path_prefix two)⟩
  · intro p
    exact ⟨here, Or.inl p⟩

/-- If the next site is empty, a first jump of length two is the only option. -/
theorem path_greedy_two {row : ℤ → Prop} (n : ℕ) (i : ℤ)
    (here : row i) (empty : ¬ row (i+1)) :
    HasPath row (n+1) i ↔ HasPath row n (i+2) := by
  constructor
  · intro p
    exact p.2.resolve_left (fun one => empty (path_start one))
  · intro p
    exact ⟨here, Or.inr p⟩

/-- Count ones up to the first pair of zeros in a finite window. -/
def tally (row : ℤ → Bool) : ℕ → ℤ → ℕ
  | 0, _ => 0
  | 1, i => if row i then 1 else 0
  | n+2, i =>
      if row i then 1 + tally row (n+1) (i+1)
      else if row (i+1) then 1 + tally row n (i+2) else 0

theorem tally_from_occupied (row : ℤ → Bool) (width : ℕ) (i : ℤ)
    (occupied : row i = true) :
    tally row (width+1) i = 1 + tally row width (i+1) := by
  cases width with
  | zero => simp [tally, occupied]
  | succ width => simp [tally, occupied]

private theorem hasPath_iff_tally (row : ℤ → Bool) (n : ℕ) (i : ℤ) (width : ℕ)
    (wide : 2*n+1 ≤ width) (occupied : row i = true) :
    HasPath (fun j => row j = true) n i ↔ n+1 ≤ tally row width i := by
  induction n generalizing i width with
  | zero =>
    cases width with
    | zero => omega
    | succ w =>
      rw [tally_from_occupied row w i occupied]
      exact ⟨fun _ => by omega, fun _ => occupied⟩
  | succ n ih =>
    obtain ⟨w, rfl⟩ : ∃ w, width = w + 2 + 1 := ⟨width-3, by omega⟩
    rw [tally_from_occupied row (w+2) i occupied]
    by_cases next : row (i+1) = true
    · rw [path_greedy_one n i occupied next, ih (i+1) (w+2) (by omega) next]
      omega
    · have nextFalse : row (i+1) = false := Bool.eq_false_iff.mpr next
      rw [path_greedy_two n i occupied next]
      by_cases second : row (i+2) = true
      · have same : i+1+1 = i+2 := by omega
        have sameCount : tally row (w+2) (i+1) = tally row (w+1) (i+2) := by
          rw [tally, if_neg (by simp [nextFalse]), same, if_pos second,
            tally_from_occupied row w (i+2) second]
          congr 2
          omega
        rw [sameCount, ih (i+2) (w+1) (by omega) second]
        omega
      · have secondFalse : row (i+2) = false := Bool.eq_false_iff.mpr second
        have emptyTail : tally row (w+2) (i+1) = 0 := by
          simp [tally, nextFalse, show i+1+1 = i+2 by omega, secondFalse]
        rw [emptyTail]
        exact ⟨fun p => (second (path_start p)).elim, fun h => by omega⟩

theorem run_iff_tally (row : ℤ → Bool) (n : ℕ) (i : ℤ) :
    run (fun j => row j = true) n i ↔
      row (i - (n : ℤ)) = true ∧ n+1 ≤ tally row (2*n+1) (i - (n : ℤ)) := by
  rw [run_iff_path]
  constructor
  · intro p
    have occupied := path_start p
    exact ⟨occupied, (hasPath_iff_tally row n _ _ le_rfl occupied).mp p⟩
  · rintro ⟨occupied, enough⟩
    exact (hasPath_iff_tally row n _ _ le_rfl occupied).mpr enough

end PvsNP.MonotoneRule224

theorem solution (seed : ℤ → Bool) (state : ℕ → ℤ → Prop) (scan : ℕ → ℤ → ℕ)
    (initial : ∀ i, state 0 i ↔ seed i = true)
    (step : ∀ t i, state (t+1) i ↔ state t (i-1) ∧ (state t i ∨ state t (i+1)))
    (empty : ∀ i, scan 0 i = 0)
    (single : ∀ i, scan 1 i = if seed i then 1 else 0)
    (extend : ∀ w i, scan (w+2) i =
      if seed i then 1 + scan (w+1) (i+1)
      else if seed (i+1) then 1 + scan w (i+2) else 0)
    (T : ℕ) (z : ℤ) :
    state T z ↔ seed (z - (T : ℤ)) = true ∧
      T+1 ≤ scan (2*T+1) (z - (T : ℤ)) := by
  have stateEq (t : ℕ) (i : ℤ) :
      state t i ↔ PvsNP.MonotoneRule224.run (fun j => seed j = true) t i := by
    induction t generalizing i with
    | zero => exact initial i
    | succ t ih => rw [step, PvsNP.MonotoneRule224.run, ih (i-1), ih i, ih (i+1)]
  have scanEq (w : ℕ) (i : ℤ) : scan w i = PvsNP.MonotoneRule224.tally seed w i := by
    induction w using Nat.twoStepInduction generalizing i with
    | zero => exact empty i
    | one => exact single i
    | more w ih0 ih1 =>
      rw [extend, PvsNP.MonotoneRule224.tally, ih0 (i+2), ih1 (i+1)]
  rw [stateEq, scanEq]
  exact PvsNP.MonotoneRule224.run_iff_tally seed T z
