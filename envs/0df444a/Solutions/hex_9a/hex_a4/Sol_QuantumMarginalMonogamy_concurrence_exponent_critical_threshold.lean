-- Prove2me | solution 1 for QuantumMarginalMonogamy.concurrence_exponent_critical_threshold
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T14:05:29.239434+00:00
-- url     : https://prove2.me/submissions/968e595f-23bb-4b4b-8e31-a2239a9766f9

import Mathlib
import Definitions.hex_3c.hex_92.Def_QuantumMarginalMonogamy_8NZR4H

open QuantumMarginalMonogamy
theorem solution
    (n s eps : Int) (hn : 3 ≤ n) (heps : 0 < eps) (hsmall : 4 * eps < s) :
    let c1sq := 4 * eps * (s - eps) * (n - 1) ^ 2
    let cjsq := 4 * eps * ((n - 1) * s - eps)
    c1sq < (n - 1) * cjsq ∧
    (n - 1) * cjsq ^ 2 < c1sq ^ 2 := by
  intro c1sq cjsq
  have hn1 : 2 ≤ n - 1 := by omega
  have hs : 0 < s := by linarith
  constructor
  · show 4 * eps * (s - eps) * (n - 1) ^ 2 < (n - 1) * (4 * eps * ((n - 1) * s - eps))
    have : 0 < 4 * eps * (n - 1) * ((n-1) * (s - eps) - ((n - 1) * s - eps)) * (-1) := by
      have : (n-1) * (s - eps) - ((n - 1) * s - eps) = -(n-2)*eps := by ring
      rw [this]; have : 0 < (n-2) * eps := by apply mul_pos <;> omega
      nlinarith [mul_pos (mul_pos (by linarith : (0:Int) < 4*eps) (by linarith : (0:Int) < n-1)) this]
    nlinarith
  · show (n - 1) * (4 * eps * ((n - 1) * s - eps)) ^ 2 < (4 * eps * (s - eps) * (n - 1) ^ 2) ^ 2
    obtain ⟨m, hm⟩ : ∃ m : Int, m = n - 1 := ⟨_, rfl⟩
    rw [← hm] at hn1 ⊢
    have hm0 : 0 < m := by linarith
    have hse : 0 < s - eps := by linarith
    have h1 : 0 < (m * s - eps) := by nlinarith
    have h2 : (m * s - eps) < m * s := by linarith
    have h3 : (m * s - eps) ^ 2 < (m * s) ^ 2 := by nlinarith
    have h4 : 9 * s ≤ 12 * (s - eps) := by linarith
    have h5 : 3 * s ≤ 4 * (s - eps) := by linarith
    have h6 : 9 * s ^ 2 ≤ 16 * (s - eps) ^ 2 := by nlinarith
    have h7 : (m * s) ^ 2 * 16 < 16 * m ^ 3 * (s - eps) ^ 2 := by
      have : 0 < m ^ 2 * s ^ 2 := by positivity
      nlinarith [mul_le_mul_of_nonneg_left h6 (by positivity : (0:Int) ≤ m ^ 3), mul_nonneg hm0.le this.le]
    have h8 : (m * s - eps) ^ 2 < m ^ 3 * (s - eps) ^ 2 := by nlinarith
    have hA : 0 < (4 * eps) ^ 2 * m := by positivity
    have := mul_lt_mul_of_pos_left h8 hA
    nlinarith [this]
