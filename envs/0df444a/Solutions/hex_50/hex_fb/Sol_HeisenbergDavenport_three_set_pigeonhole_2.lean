-- Prove2me | solution 2 for HeisenbergDavenport.three_set_pigeonhole
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T15:08:14.550766+00:00
-- url     : https://prove2.me/submissions/63405567-d75e-4197-a4db-7348127fc950

import Definitions.hex_db.hex_70.Def_HeisenbergDavenport_8MG8J9

open HeisenbergDavenport

theorem solution (P Q R : Nat → Bool) :
    ∀ n : Nat, 2 * n < countPred P n + countPred Q n + countPred R n →
      ∃ x : Nat, x < n ∧ P x = true ∧ Q x = true ∧ R x = true
  | 0, h => by simp [countPred] at h
  | n + 1, h => by
    have h_step : countPred P (n + 1) + countPred Q (n + 1) + countPred R (n + 1) =
        (countPred P n + countPred Q n + countPred R n) +
        ((if P n then 1 else 0) + (if Q n then 1 else 0) + (if R n then 1 else 0)) := by
      simp [countPred]; omega
    by_cases htop : P n = true ∧ Q n = true ∧ R n = true
    · exact ⟨n, by omega, htop⟩
    · have hind : (if P n then 1 else 0) + (if Q n then 1 else 0) + (if R n then 1 else 0) ≤ 2 := by
        cases hP : P n <;> cases hQ : Q n <;> cases hR : R n <;> simp_all
      have hrec : 2 * n < countPred P n + countPred Q n + countPred R n := by omega
      rcases solution P Q R n hrec with ⟨x, hxlt, hx⟩
      exact ⟨x, by omega, hx⟩
