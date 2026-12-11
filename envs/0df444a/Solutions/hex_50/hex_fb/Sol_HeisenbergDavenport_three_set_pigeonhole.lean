-- Prove2me | solution 1 for HeisenbergDavenport.three_set_pigeonhole
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-11T15:02:41.50578+00:00
-- url     : https://prove2.me/submissions/200d02d3-4eba-4286-b586-cdb380a9f080

import Definitions.hex_db.hex_70.Def_HeisenbergDavenport_8MG8J9

open HeisenbergDavenport
theorem solution (P Q R : Nat → Bool) :
    ∀ n : Nat, 2 * n < countPred P n + countPred Q n + countPred R n →
      ∃ x : Nat, x < n ∧ P x = true ∧ Q x = true ∧ R x = true := by
  intro n
  induction n with
  | zero => intro h; simp [countPred] at h
  | succ n ih =>
    intro h
    simp only [countPred] at h
    by_cases hp : P n = true <;> by_cases hq : Q n = true <;> by_cases hr : R n = true
    · exact ⟨n, by omega, hp, hq, hr⟩
    all_goals
      obtain ⟨x, hx, h1, h2, h3⟩ := ih (by simp [hp, hq, hr] at h; omega)
      exact ⟨x, by omega, h1, h2, h3⟩
