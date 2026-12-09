-- Prove2me | solution 1 for ProportionalBipartite.propBounds_exact_2k
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T14:42:31.912452+00:00
-- url     : https://prove2.me/submissions/ca1e5003-87cd-4471-a86b-939c6f29d2dc

import Definitions.hex_5c.hex_27.Def_ProportionalBipartiteCore_96180M
import Theorems.hex_78.hex_63.Thm_ProportionalBipartite_div_lt_of_lt_mul_constructive

open ProportionalBipartite ProportionalBipartite.PinchParams PinchParams

theorem solution {k : Nat} (hk : 1 ≤ k) :
    propLower (2 * k) k = 2 ∧ propUpper (2 * k) k = 2 := by
  unfold propLower propUpper
  have h1 : (2 * k) / k = 2 := by
    rw [Nat.mul_comm]
    exact Nat.mul_div_right 2 hk
  have h2 : (2 * k + k - 1) / k = 2 := by
    have hlo : 2 * k ≤ 2 * k + k - 1 := by omega
    have hhi : 2 * k + k - 1 < k * 3 := by omega
    have hge2 : 2 ≤ (2 * k + k - 1) / k := by
      have := Nat.div_le_div_right (c := k) hlo
      rw [h1] at this
      exact this
    have hlt3 : (2 * k + k - 1) / k < 3 := div_lt_of_lt_mul_constructive hhi
    omega
  exact ⟨h1, h2⟩
