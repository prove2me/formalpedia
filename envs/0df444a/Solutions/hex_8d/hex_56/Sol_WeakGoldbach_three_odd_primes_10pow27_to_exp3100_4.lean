-- Prove2me | solution 4 for WeakGoldbach.three_odd_primes_10pow27_to_exp3100
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T09:27:35.376128+00:00
-- url     : https://prove2.me/submissions/86e9f319-720e-4275-932c-ad12caefb826

import Theorems.hex_03.hex_a3.Thm_WeakGoldbach_three_odd_primes_ge_10pow27

/-
The analytic statement for every odd $n \ge 10^{27}$ is already established on the
platform (`WeakGoldbach.three_odd_primes_ge_10pow27`). The present node is the
sub-range $10^{27} \le n < e^{3100}$, so it is an immediate corollary: the lower
hypothesis $10^{27} \le n$ is exactly what the general statement needs, and the upper
bound $n < e^{3100}$ is not used.
-/

theorem solution (n : ℕ) (hlo : 10 ^ 27 ≤ n) (hhi : (n : ℝ) < Real.exp 3100)
    (hodd : Odd n) :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧
      Odd p ∧ Odd q ∧ Odd r ∧ n = p + q + r := by
  exact WeakGoldbach.three_odd_primes_ge_10pow27 n hlo hodd
