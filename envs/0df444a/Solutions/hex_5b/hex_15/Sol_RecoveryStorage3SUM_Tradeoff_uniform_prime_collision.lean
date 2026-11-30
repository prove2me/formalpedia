-- Prove2me | solution 1 for RecoveryStorage3SUM.Tradeoff.uniform_prime_collision
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T04:49:54.695747+00:00
-- url     : https://prove2.me/submissions/cf19979c-e3df-4249-bf28-d2121e2a5f22

import Mathlib
set_option autoImplicit false
theorem solution (d : ℤ) (hd : d ≠ 0) (Pr : Finset ℕ) (P : ℕ) (hP : 2 ≤ P)
    (hPr : ∀ q ∈ Pr, q.Prime ∧ P ≤ q) (hne : Pr.Nonempty) :
    ((Pr.filter (fun q : ℕ => (q : ℤ) ∣ d)).card : ℝ) / Pr.card ≤
      Real.log (d.natAbs : ℝ) / (Real.log P * Pr.card) := by
  set S := Pr.filter (fun q : ℕ => (q : ℤ) ∣ d)
  have hS : ∀ q ∈ S, q.Prime ∧ P ≤ q ∧ (q : ℤ) ∣ d := by
    intro q hq
    rw [Finset.mem_filter] at hq
    exact ⟨(hPr q hq.1).1, (hPr q hq.1).2, hq.2⟩
  have hdiv : (∏ q ∈ S, q) ∣ d.natAbs := by
    apply Finset.prod_primes_dvd
    · intro a ha; exact (hS a ha).1.prime
    · intro a ha; exact Int.natCast_dvd.mp (hS a ha).2.2
  have hpos : 0 < d.natAbs := Int.natAbs_pos.mpr hd
  have hpow : P ^ S.card ≤ d.natAbs :=
    (Finset.pow_card_le_prod S id P (fun q hq => (hS q hq).2.1)).trans (Nat.le_of_dvd hpos hdiv)
  have hPr1 : (1 : ℝ) < P := by exact_mod_cast (show 1 < P by omega)
  have hlogP : 0 < Real.log P := Real.log_pos hPr1
  have hcount : (S.card : ℝ) * Real.log P ≤ Real.log (d.natAbs : ℝ) := by
    rw [← Real.log_pow]
    apply Real.log_le_log (by positivity)
    exact_mod_cast hpow
  have hc : (0 : ℝ) < Pr.card := by exact_mod_cast hne.card_pos
  rw [div_le_div_iff₀ hc (by positivity)]
  nlinarith
