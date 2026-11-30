-- Prove2me | solution 1 for PvsNP.first_untracked_changed_sample_eq_endpoint
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-11-28T02:06:23.271869+00:00
-- url     : https://prove2.me/submissions/5755c145-60af-4632-b613-989e8faa29a2

import Mathlib.Data.Finset.Basic
import Mathlib.Data.Int.Basic
import Mathlib.Logic.Function.Basic
import Lean.Elab.Tactic.Omega

set_option autoImplicit false

namespace PvsNP

/-- A unit move after writing at most one newly dirty cell preserves an
interval with clean interior. The endpoints are dirty cells or sentinels. -/
theorem untracked_dirty_bounds_step (dirty : Finset ℤ)
    (left right lo hi head next : ℤ) (written : Bool)
    (inside : left < head ∧ head < right)
    (unit : head - 1 ≤ next ∧ next ≤ head + 1)
    (leftEnd : left = lo ∨ left ∈ dirty) (rightEnd : right = hi ∨ right ∈ dirty)
    (clean : ∀ a ∈ dirty, a ≤ left ∨ right ≤ a) :
    let updated := if written then insert head dirty else dirty
    let left' := if written = true ∧ head < next then head else left
    let right' := if written = true ∧ next ≤ head then head else right
    left' ≤ next ∧ next ≤ right' ∧
      (left' = lo ∨ left' ∈ updated) ∧ (right' = hi ∨ right' ∈ updated) ∧
      ∀ a ∈ updated, a ≤ left' ∨ right' ≤ a := by
  dsimp only
  cases w : written
  · simp only [Bool.false_eq_true, false_and, if_false]
    exact ⟨by omega, by omega, leftEnd, rightEnd, clean⟩
  · by_cases moveRight : head < next
    · have notLeft : ¬ next ≤ head := by omega
      simp only [if_true, true_and, if_pos moveRight, if_neg notLeft]
      have endR : right = hi ∨ right ∈ insert head dirty :=
        rightEnd.imp id Finset.mem_insert_of_mem
      refine ⟨by omega, by omega, Or.inr (Finset.mem_insert_self _ _), endR, ?_⟩
      intro a belongs
      rcases Finset.mem_insert.mp belongs with equal | old
      · exact Or.inl (by omega)
      · rcases clean a old with before | after
        · exact Or.inl (by omega)
        · exact Or.inr after
    · have moveLeft : next ≤ head := by omega
      simp only [if_true, true_and, if_neg moveRight, if_pos moveLeft]
      have endL : left = lo ∨ left ∈ insert head dirty :=
        leftEnd.imp id Finset.mem_insert_of_mem
      refine ⟨by omega, moveLeft, endL, Or.inr (Finset.mem_insert_self _ _), ?_⟩
      intro a belongs
      rcases Finset.mem_insert.mp belongs with equal | old
      · exact Or.inr (by omega)
      · rcases clean a old with before | after
        · exact Or.inl before
        · exact Or.inr (by omega)

/-- While the head lies between the maintained endpoints, its sampled cell
is dirty exactly at a nonsentinel endpoint. -/
theorem untracked_dirty_sample_iff_endpoint (dirty : Finset ℤ)
    (left right lo hi head : ℤ)
    (within : left ≤ head ∧ head ≤ right) (inRange : lo < head ∧ head < hi)
    (leftEnd : left = lo ∨ left ∈ dirty) (rightEnd : right = hi ∨ right ∈ dirty)
    (clean : ∀ a ∈ dirty, a ≤ left ∨ right ≤ a) :
    head ∈ dirty ↔ head = left ∨ head = right := by
  constructor
  · intro mem
    rcases clean head mem with before | after
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  · rintro (l | r)
    · rcases leftEnd with sentinel | mem
      · omega
      · simpa [l] using mem
    · rcases rightEnd with sentinel | mem
      · omega
      · simpa [r] using mem

end PvsNP


namespace PvsNP

/-- Track the two endpoint positions without representing the untracked
tape cells. A single step either keeps the interval or shrinks it. -/
def updateDirtyBounds (left right head next : ℤ) (written : Bool) : ℤ × ℤ :=
  (if written = true ∧ head < next then head else left,
   if written = true ∧ next ≤ head then head else right)

/-- The endpoint trace depends only on the addresses sampled, the direction
of their moves, and the new symbols written outside the tracked set. -/
def dirtyBoundsTrace {Symbol : Type} [DecidableEq Symbol]
    (baseline : ℤ → Symbol) (tracked : Finset ℤ)
    (head : ℕ → ℤ) (write : ℕ → Symbol) (lo hi : ℤ) : ℕ → ℤ × ℤ
  | 0 => (lo, hi)
  | t + 1 =>
    let ends := dirtyBoundsTrace baseline tracked head write lo hi t
    updateDirtyBounds ends.1 ends.2 (head t) (head (t + 1))
      (decide (head t ∉ tracked ∧ write t ≠ baseline (head t)))

private theorem updateDirtyCells {Symbol : Type} [DecidableEq Symbol]
    (baseline actual : ℤ → Symbol) (tracked dirty : Finset ℤ) (head : ℤ) (write : Symbol)
    (clean : head ∉ dirty)
    (describes : ∀ p, p ∈ dirty ↔ p ∉ tracked ∧ actual p ≠ baseline p) :
    ∀ p, p ∈ (if decide (head ∉ tracked ∧ write ≠ baseline head) then insert head dirty else dirty)
      ↔ p ∉ tracked ∧ Function.update actual head write p ≠ baseline p := by
  intro p
  by_cases same : p = head
  · subst p
    by_cases changes : head ∉ tracked ∧ write ≠ baseline head
    · simp [changes]
    · simp [changes, clean]
  · by_cases changes : head ∉ tracked ∧ write ≠ baseline head <;>
      simp [changes, same, Function.update_of_ne, describes p]

/-- On a trace with no earlier noninitial sample outside the tracked set,
the first such sample is detected exactly by hitting an endpoint. -/
theorem dirty_bounds_trace_detects_first_untracked_sample {Symbol : Type}
    [DecidableEq Symbol] (baseline : ℤ → Symbol) (tracked : Finset ℤ)
    (head : ℕ → ℤ) (write : ℕ → Symbol) (tape : ℕ → ℤ → Symbol)
    (horizon : ℕ) (leftSentinel rightSentinel : ℤ)
    (initial : tape 0 = baseline)
    (advance : ∀ j < horizon, head j - 1 ≤ head (j + 1) ∧ head (j + 1) ≤ head j + 1)
    (changes : ∀ j < horizon, tape (j + 1) = Function.update (tape j) (head j) (write j))
    (reached : ∀ j ≤ horizon, leftSentinel < head j ∧ head j < rightSentinel)
    (valid : ∀ j < horizon, head j ∈ tracked ∨ tape j (head j) = baseline (head j)) :
    let ends := dirtyBoundsTrace baseline tracked head write leftSentinel rightSentinel horizon
    (head horizon ∉ tracked ∧ tape horizon (head horizon) ≠ baseline (head horizon)) ↔
      head horizon = ends.1 ∨ head horizon = ends.2 := by
  let ends := dirtyBoundsTrace baseline tracked head write leftSentinel rightSentinel
  have invariant (i : ℕ) (le : i ≤ horizon) :
      ∃ dirty : Finset ℤ,
        (∀ p, p ∈ dirty ↔ p ∉ tracked ∧ tape i p ≠ baseline p) ∧
        ((ends i).1 ≤ head i ∧ head i ≤ (ends i).2) ∧
        ((ends i).1 = leftSentinel ∨ (ends i).1 ∈ dirty) ∧
        ((ends i).2 = rightSentinel ∨ (ends i).2 ∈ dirty) ∧
        ∀ p ∈ dirty, p ≤ (ends i).1 ∨ (ends i).2 ≤ p := by
    induction i with
    | zero =>
        obtain ⟨l, r⟩ := reached 0 le
        refine ⟨∅, ?_, ⟨l.le, r.le⟩, Or.inl rfl, Or.inl rfl, ?_⟩
        · simp [initial]
        · simp
    | succ i ih =>
        have before : i < horizon := by omega
        obtain ⟨dirty, describes, within, leftEnd, rightEnd, clean⟩ := ih (by omega)
        have cleanHead : head i ∉ dirty := by
          intro mem
          obtain ⟨notTracked, differs⟩ := (describes _).mp mem
          exact (valid i before).elim notTracked differs
        have away : ¬ (head i = (ends i).1 ∨ head i = (ends i).2) :=
          fun equal => cleanHead ((untracked_dirty_sample_iff_endpoint dirty _ _ _ _ _
            within (reached i (by omega)) leftEnd rightEnd clean).mpr equal)
        have inside : (ends i).1 < head i ∧ head i < (ends i).2 := by omega
        let written := decide (head i ∉ tracked ∧ write i ≠ baseline (head i))
        let nextDirty := if written then insert (head i) dirty else dirty
        have symbols (p : ℤ) :
            p ∈ nextDirty ↔ p ∉ tracked ∧ tape (i + 1) p ≠ baseline p := by
          rw [changes i before]
          exact updateDirtyCells baseline (tape i) tracked dirty (head i) (write i)
            cleanHead describes p
        refine ⟨nextDirty, symbols, ?_⟩
        obtain ⟨l, r, dl, dr, free⟩ := untracked_dirty_bounds_step dirty
          (ends i).1 (ends i).2 leftSentinel rightSentinel (head i) (head (i + 1))
          written inside (advance i before) leftEnd rightEnd clean
        exact ⟨⟨l, r⟩, dl, dr, free⟩
  obtain ⟨dirty, describes, within, leftEnd, rightEnd, clean⟩ :=
    invariant horizon (Nat.le_refl horizon)
  exact (describes (head horizon)).symm.trans
    (untracked_dirty_sample_iff_endpoint dirty _ _ _ _ _ within
      (reached horizon (Nat.le_refl horizon)) leftEnd rightEnd clean)

end PvsNP

theorem solution {Symbol : Type} [DecidableEq Symbol]
    (baseline : ℤ → Symbol) (tracked : Finset ℤ)
    (head : ℕ → ℤ) (write : ℕ → Symbol) (tape : ℕ → ℤ → Symbol)
    (horizon : ℕ) (leftSentinel rightSentinel : ℤ) (bounds : ℕ → ℤ × ℤ)
    (initial : tape 0 = baseline) (initialBounds : bounds 0 = (leftSentinel, rightSentinel))
    (advance : ∀ j < horizon, head j - 1 ≤ head (j + 1) ∧ head (j + 1) ≤ head j + 1)
    (changes : ∀ j < horizon, tape (j + 1) = Function.update (tape j) (head j) (write j))
    (reached : ∀ j ≤ horizon, leftSentinel < head j ∧ head j < rightSentinel)
    (valid : ∀ j < horizon, head j ∈ tracked ∨ tape j (head j) = baseline (head j))
    (update : ∀ j < horizon, bounds (j + 1) =
      (if (head j ∉ tracked ∧ write j ≠ baseline (head j)) ∧ head j < head (j + 1)
          then head j else (bounds j).1,
       if (head j ∉ tracked ∧ write j ≠ baseline (head j)) ∧ head (j + 1) ≤ head j
          then head j else (bounds j).2)) :
    (head horizon ∉ tracked ∧ tape horizon (head horizon) ≠ baseline (head horizon)) ↔
      head horizon = (bounds horizon).1 ∨ head horizon = (bounds horizon).2 := by
  have equals (j : ℕ) (within : j ≤ horizon) :
      bounds j = PvsNP.dirtyBoundsTrace baseline tracked head write leftSentinel rightSentinel j := by
    induction j with
    | zero => exact initialBounds
    | succ j ih =>
        rw [update j (by omega), ih (by omega)]
        simp [PvsNP.dirtyBoundsTrace, PvsNP.updateDirtyBounds]
  rw [equals horizon (Nat.le_refl _)]
  exact PvsNP.dirty_bounds_trace_detects_first_untracked_sample
    baseline tracked head write tape horizon leftSentinel rightSentinel initial
    advance changes reached valid
