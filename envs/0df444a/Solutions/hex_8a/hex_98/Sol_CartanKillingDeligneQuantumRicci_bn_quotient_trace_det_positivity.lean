-- Prove2me | solution 1 for CartanKillingDeligneQuantumRicci.bn_quotient_trace_det_positivity
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T09:36:14.590955+00:00
-- url     : https://prove2.me/submissions/ba41608b-04dc-4810-bec3-d5a2921399be

import Mathlib

theorem solution (n : Int) (hn : n ≥ 3) :
    let n2 := n * n
    let n3 := n2 * n
    let n4 := n2 * n2
    let n5 := n4 * n
    let P := 2 * n2 - 2 * n - 1
    let D := 4 * n * (2 * n - 3) * P
    let q00D := 24 * n5 - 80 * n4 + 58 * n3 + 14 * n2 - 3 * n - 4
    let q01D := -4 * (n - 2) * (4 * n4 - 2 * n3 - 4 * n2 - 3 * n + 2)
    let q10D := -2 * (4 * n4 - 2 * n3 - 4 * n2 - 3 * n + 2)
    let q11D := 2 * (4 * n5 - 14 * n4 + 22 * n3 - 5 * n2 - 19 * n + 8)
    let trN := 16 * n4 - 30 * n3 + 6 * n2 + 11 * n - 4
    let detN := (n - 1) * (24 * n5 - 96 * n4 + 98 * n3 + 22 * n2 - 67 * n + 20)
    q00D + q11D = (2 * n - 3) * trN ∧
    q00D * q11D - q01D * q10D = 2 * n * (2 * n - 3) * P * detN ∧
    D > 0 ∧ trN > 0 ∧ detN > 0 ∧
    (q00D - q11D) * (q00D - q11D) + 4 * q01D * q10D > 0 := by
  intro n2 n3 n4 n5 P D q00D q01D q10D q11D trN detN
  obtain ⟨m, rfl⟩ : ∃ m : Int, n = m + 3 := ⟨n - 3, by ring⟩
  have hm : 0 ≤ m := by omega
  have h2 := pow_nonneg hm 2
  have h3 := pow_nonneg hm 3
  have h4 := pow_nonneg hm 4
  have h5 := pow_nonneg hm 5
  have h6 := pow_nonneg hm 6
  have h7 := pow_nonneg hm 7
  have h8 := pow_nonneg hm 8
  have h9 := pow_nonneg hm 9
  have h10 := pow_nonneg hm 10
  simp only [n2, n3, n4, n5, P, D, q00D, q01D, q10D, q11D, trN, detN]
  refine ⟨by ring, by ring, ?_, ?_, ?_, ?_⟩ <;> nlinarith [h2, h3, h4, h5, h6, h7, h8, h9, h10]
