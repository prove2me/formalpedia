-- Prove2me | solution 5 for WeakGoldbach.three_odd_primes_ge_exp3100
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T09:27:35.319094+00:00
-- url     : https://prove2.me/submissions/c71dd997-576a-42dc-ba70-d3d978c461c6

import Theorems.hex_03.hex_a3.Thm_WeakGoldbach_three_odd_primes_ge_10pow27
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-
The tail $n \ge e^{3100}$ is contained in the analytic range $n \ge 10^{27}$, which is
already established (`WeakGoldbach.three_odd_primes_ge_10pow27`). The comparison
$e^{3100} \ge 10^{27}$ is made explicit: $e^{100} \ge 101$ by `Real.add_one_le_exp`, so
$e^{3100} = (e^{100})^{31} \ge 101^{31} \ge 10^{27}$; the integer lower bound
$10^{27} \le n$ then follows by coercion.
-/

theorem solution (n : ℕ) (hn : Real.exp 3100 ≤ (n : ℝ)) (hodd : Odd n) :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧
      Odd p ∧ Odd q ∧ Odd r ∧ n = p + q + r := by
  have hbase : (101 : ℝ) ≤ Real.exp 100 := by
    linarith [Real.add_one_le_exp (100 : ℝ)]
  have hfloor : (10 : ℝ) ^ 27 ≤ Real.exp 3100 := by
    calc
      (10 : ℝ) ^ 27 ≤ 101 ^ 31 := by norm_num
      _ ≤ (Real.exp 100) ^ 31 := pow_le_pow_left₀ (by norm_num) hbase 31
      _ = Real.exp 3100 := by rw [← Real.exp_nat_mul]; norm_num
  have hlo : 10 ^ 27 ≤ n := by exact_mod_cast hfloor.trans hn
  exact WeakGoldbach.three_odd_primes_ge_10pow27 n hlo hodd
