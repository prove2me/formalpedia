-- Prove2me | solution 1 for RecoveryStorage3SUM.Tradeoff.bad_primes_log
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T03:28:49.676214+00:00
-- url     : https://prove2.me/submissions/8476ec77-860e-423e-8c93-9664111c87be

import Mathlib
set_option autoImplicit false
theorem solution (d : ℤ) (hd : d ≠ 0) (S : Finset ℕ) (P : ℕ) (hP : 2 ≤ P)
    (hS : ∀ q ∈ S, q.Prime ∧ P ≤ q ∧ (q : ℤ) ∣ d) :
    (S.card : ℝ) ≤ Real.log (d.natAbs : ℝ) / Real.log P := by
  have hdiv : (∏ q ∈ S, q) ∣ d.natAbs := by
    apply Finset.prod_primes_dvd
    · intro a ha; exact (hS a ha).1.prime
    · intro a ha; exact Int.natCast_dvd.mp (hS a ha).2.2
  have hpos : 0 < d.natAbs := Int.natAbs_pos.mpr hd
  have hpow : P ^ S.card ≤ d.natAbs :=
    (Finset.pow_card_le_prod S id P (fun q hq => (hS q hq).2.1)).trans (Nat.le_of_dvd hpos hdiv)
  have hPr : (1 : ℝ) < P := by exact_mod_cast (show 1 < P by omega)
  have hlogP : 0 < Real.log P := Real.log_pos hPr
  rw [le_div_iff₀ hlogP, ← Real.log_pow]
  apply Real.log_le_log (by positivity)
  exact_mod_cast hpow
