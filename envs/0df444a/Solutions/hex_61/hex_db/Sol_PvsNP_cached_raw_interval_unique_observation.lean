-- Prove2me | solution 1 for PvsNP.cached_raw_interval_unique_observation
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-11-28T00:18:00.222809+00:00
-- url     : https://prove2.me/submissions/69e18d16-c08d-4840-afe2-5c1557b98ba0

import Lean.Elab.Tactic.Omega
import Mathlib.Order.Monotone.Basic
import Mathlib.Data.Nat.Basic

set_option autoImplicit false

theorem solution
    (position : ℕ → ℕ) (cached advance : ℕ → Bool)
    (headStep : ∀ j, position (j + 1) = position j + (advance j).toNat)
    (cacheStep : ∀ j, cached (j + 1) = !advance j)
    (start stop i : ℕ) (ordered : start ≤ stop) :
    (position start + (cached start).toNat ≤ i ∧
      i < position stop + (cached stop).toNat) ↔
      ∃! j, start ≤ j ∧ j < stop ∧ cached j = false ∧ position j = i := by
  let next : ℕ → ℕ := fun j => position j + (cached j).toNat
  change (next start ≤ i ∧ i < next stop) ↔ _
  have step (j : ℕ) : next (j + 1) = next j + (!cached j).toNat := by
    dsimp only [next]
    rw [headStep, cacheStep]
    cases advance j <;> cases cached j <;> simp
  have nondecreasing : Monotone next := by
    apply monotone_nat_of_le_succ
    intro j
    rw [step]
    exact Nat.le_add_right _ _
  have fresh (j : ℕ) (miss : cached j = false) :
      next j = position j ∧ next (j + 1) = position j + 1 := by
    constructor
    · simp [next, miss]
    · rw [step]
      simp [next, miss]
  have find (endTime : ℕ) (within : start ≤ endTime) (lo : next start ≤ i)
      (hi : i < next endTime) :
      ∃ j, start ≤ j ∧ j < endTime ∧ cached j = false ∧ position j = i := by
    induction endTime with
    | zero =>
        have atZero : start = 0 := by omega
        rw [atZero] at lo
        omega
    | succ endTime ih =>
        have startBefore : start ≤ endTime := by
          by_contra bad
          have equal : start = endTime + 1 := by omega
          rw [equal] at lo
          omega
        by_cases earlier : i < next endTime
        · obtain ⟨j, afterStart, finish, miss, whereBit⟩ := ih startBefore earlier
          exact ⟨j, afterStart, by omega, miss, whereBit⟩
        · have miss : cached endTime = false := by
            cases flag : cached endTime
            · rfl
            · have unchanged : next (endTime + 1) = next endTime := by
                simpa [flag] using step endTime
              rw [unchanged] at hi
              exact False.elim (earlier hi)
          obtain ⟨here, after⟩ := fresh endTime miss
          exact ⟨endTime, startBefore, by omega, miss, by omega⟩
  constructor
  · rintro ⟨lo, hi⟩
    obtain ⟨j, afterStart, finish, miss, whereBit⟩ := find stop ordered lo hi
    refine ⟨j, ⟨afterStart, finish, miss, whereBit⟩, ?_⟩
    intro k hk
    obtain ⟨hereJ, afterJ⟩ := fresh j miss
    obtain ⟨hereK, afterK⟩ := fresh k hk.2.2.1
    have whereK := hk.2.2.2
    by_contra different
    rcases lt_or_gt_of_ne different with earlier | later
    · have order := nondecreasing (show k + 1 ≤ j by omega)
      omega
    · have order := nondecreasing (show j + 1 ≤ k by omega)
      omega
  · rintro ⟨j, ⟨afterStart, finish, miss, whereBit⟩, _⟩
    obtain ⟨here, after⟩ := fresh j miss
    have low := nondecreasing afterStart
    have high := nondecreasing (show j + 1 ≤ stop by omega)
    exact ⟨by omega, by omega⟩
