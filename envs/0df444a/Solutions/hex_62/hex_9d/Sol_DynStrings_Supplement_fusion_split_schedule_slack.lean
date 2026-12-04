-- Prove2me | solution 1 for DynStrings.Supplement.fusion_split_schedule_slack
-- status  : ACCEPTED   (prove)
-- author  : @ajhconway
-- created : 2026-12-04T13:51:16.947563+00:00
-- url     : https://prove2.me/submissions/e1bfe5b9-02aa-4d83-80f1-f81e4a82f352

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Tauto

namespace DynStrings.Supplement

/-- A rebuild round can absorb one newly unseen record before it copies
up to the specified quota. The rebuild finishes once the cumulative quota
for old records covers the starting count. -/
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

/-- When a split starts from two sides of size twice the desired minimum,
a quota of five copies per round completes the split within one minimum
degree's worth of updates. The source never exceeds its old four-degree
size plus that slack, and both final sides retain the minimum degree. -/
theorem fusionSplit_finishes_with_slack (left right unseen afterUpdate : ℕ → ℕ) (degree : ℕ)
    (leftStart : left 0 = 2 * degree) (rightStart : right 0 = 2 * degree)
    (backlogStart : unseen 0 ≤ left 0 + right 0)
    (leftStep : ∀ t < degree, left (t + 1) ≤ left t + 1 ∧ left t ≤ left (t + 1) + 1)
    (rightStep : ∀ t < degree, right (t + 1) ≤ right t + 1 ∧ right t ≤ right (t + 1) + 1)
    (sizeStep : ∀ t < degree, left (t + 1) + right (t + 1) ≤ left t + right t + 1)
    (update : ∀ t < degree, afterUpdate t ≤ unseen t + 1)
    (copy : ∀ t < degree, unseen (t + 1) ≤ afterUpdate t - 5) :
    unseen degree = 0 ∧ degree ≤ left degree ∧ degree ≤ right degree ∧
      ∀ t ≤ degree, left t + right t ≤ 5 * degree := by
  have hSize (t : ℕ) (ht : t ≤ degree) :
      2 * degree ≤ left t + t ∧ 2 * degree ≤ right t + t ∧
        left t + right t ≤ 4 * degree + t := by
    induction t with
    | zero =>
      rw [leftStart, rightStart]
      exact ⟨by omega, by omega, by omega⟩
    | succ t ih =>
      have hlt : t < degree := by omega
      obtain ⟨hl, hr, hp⟩ := ih (Nat.le_of_lt hlt)
      obtain ⟨_, hlStep⟩ := leftStep t hlt
      obtain ⟨_, hrStep⟩ := rightStep t hlt
      have hs := sizeStep t hlt
      exact ⟨by omega, by omega, by omega⟩
  have hBacklog : unseen 0 ≤ 4 * degree := by omega
  obtain ⟨hl, hr, _⟩ := hSize degree le_rfl
  refine ⟨fusionMigration_finishes unseen afterUpdate 5 degree (by decide) hBacklog update copy,
    by omega, by omega, ?_⟩
  intro t ht
  have hBound := (hSize t ht).2.2
  omega

end DynStrings.Supplement

open DynStrings.Supplement

theorem solution (left right unseen afterUpdate : ℕ → ℕ) (degree : ℕ)
    (leftStart : left 0 = 2 * degree) (rightStart : right 0 = 2 * degree)
    (backlogStart : unseen 0 ≤ left 0 + right 0)
    (leftStep : ∀ t < degree, left (t + 1) ≤ left t + 1 ∧ left t ≤ left (t + 1) + 1)
    (rightStep : ∀ t < degree, right (t + 1) ≤ right t + 1 ∧ right t ≤ right (t + 1) + 1)
    (sizeStep : ∀ t < degree, left (t + 1) + right (t + 1) ≤ left t + right t + 1)
    (update : ∀ t < degree, afterUpdate t ≤ unseen t + 1)
    (copy : ∀ t < degree, unseen (t + 1) ≤ afterUpdate t - 5) :
    unseen degree = 0 ∧ degree ≤ left degree ∧ degree ≤ right degree ∧
      ∀ t ≤ degree, left t + right t ≤ 5 * degree :=
  fusionSplit_finishes_with_slack left right unseen afterUpdate degree leftStart rightStart
    backlogStart leftStep rightStep sizeStep update copy
