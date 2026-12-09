-- Prove2me | solution 1 for ProportionalBipartite.propUpper_bounds_of_lt_2k
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T14:41:58.259487+00:00
-- url     : https://prove2.me/submissions/2b2fa237-d49b-4395-a7ff-02ba51e90eed

import Definitions.hex_5c.hex_27.Def_ProportionalBipartiteCore_96180M
import Theorems.hex_78.hex_63.Thm_ProportionalBipartite_div_lt_of_lt_mul_constructive

open ProportionalBipartite ProportionalBipartite.PinchParams PinchParams

theorem solution {eta k : Nat} (hk : 1 ≤ k) (hpos : 1 ≤ eta) (h : eta < 2 * k) :
    1 ≤ propUpper eta k ∧ propUpper eta k ≤ 2 := by
  unfold propUpper
  have hge : k ≤ eta + k - 1 := by omega
  have hlo : 1 ≤ (eta + k - 1) / k := by
    have := Nat.div_le_div_right (c := k) hge
    rw [Nat.div_self hk] at this
    exact this
  have hlt : eta + k - 1 < k * 3 := by omega
  have hhi : (eta + k - 1) / k < 3 := div_lt_of_lt_mul_constructive hlt
  exact ⟨hlo, by omega⟩
