-- Prove2me | solution 1 for DynStrings.Supplement.fusion_merge_occupancy_and_deadline
-- status  : ACCEPTED   (prove)
-- author  : @ajhconway
-- created : 2026-12-04T19:35:22.131693+00:00
-- url     : https://prove2.me/submissions/affeab4e-946a-4010-b8d5-3ea536b57eab

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Tauto

theorem fusionMigration_finishes (unseen afterUpdate : ℕ → ℕ) (copies limit : ℕ)
    (copiesPositive : 1 ≤ copies) (start : unseen 0 ≤ (copies - 1) * limit)
    (update : ∀ t < limit, afterUpdate t ≤ unseen t + 1)
    (copy : ∀ t < limit, unseen (t + 1) ≤ afterUpdate t - copies) :
    unseen limit = 0 := by
  have remaining (t : ℕ) (ht : t ≤ limit) : unseen t ≤ (copies - 1) * limit - (copies - 1) * t := by
    induction t with
    | zero => simpa using start
    | succ t ih =>
      rw [Nat.mul_succ]
      have hlt : t < limit := by omega
      have hOld := ih (Nat.le_of_lt hlt)
      have hUpdate := update t hlt
      have hCopy := copy t hlt
      omega
  simpa using remaining limit le_rfl


theorem solution (left right unseen afterUpdate : ℕ → ℕ)
    (degree capacity copies rounds : ℕ)
    (copiesPositive : 1 ≤ copies) (initialLeft : degree + rounds ≤ left 0)
    (initialRight : degree + rounds ≤ right 0)
    (capacitySlack : left 0 + right 0 + rounds ≤ capacity)
    (copySlack : left 0 + right 0 + 2 ≤ (copies - 1) * rounds)
    (backlogStart : unseen 0 ≤ left 0 + right 0 + 2)
    (leftStep : ∀ t < rounds, left t ≤ left (t + 1) + 1)
    (rightStep : ∀ t < rounds, right t ≤ right (t + 1) + 1)
    (sizeStep : ∀ t < rounds, left (t + 1) + right (t + 1) ≤ left t + right t + 1)
    (update : ∀ t < rounds, afterUpdate t ≤ unseen t + 1)
    (copy : ∀ t < rounds, unseen (t + 1) ≤ afterUpdate t - copies) :
    unseen rounds = 0 ∧ ∀ t ≤ rounds, degree ≤ left t ∧ degree ≤ right t ∧ left t + right t ≤ capacity := by
  have slack (t : ℕ) (ht : t ≤ rounds) :
      left 0 ≤ left t + t ∧ right 0 ≤ right t + t ∧ left t + right t ≤ left 0 + right 0 + t := by
    induction t with
    | zero => simp
    | succ t ih =>
      have ht' : t < rounds := by omega
      obtain ⟨hl, hr, hs⟩ := ih ht'.le
      have hLeft := leftStep t ht'
      have hRight := rightStep t ht'
      have hSize := sizeStep t ht'
      exact ⟨by omega, by omega, by omega⟩
  refine ⟨fusionMigration_finishes unseen afterUpdate copies rounds copiesPositive
    (backlogStart.trans copySlack) update copy, ?_⟩
  intro t ht
  obtain ⟨hl, hr, hs⟩ := slack t ht
  exact ⟨by omega, by omega, by omega⟩
