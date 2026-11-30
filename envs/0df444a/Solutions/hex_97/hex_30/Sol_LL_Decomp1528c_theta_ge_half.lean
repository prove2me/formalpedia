-- Prove2me | solution 1 for LL_Decomp1528c.theta_ge_half
-- status  : ACCEPTED   (prove)
-- author  : @kmehltretter82
-- created : 2026-11-27T18:14:20.200868+00:00
-- url     : https://prove2.me/submissions/c6a2102c-09ab-4ddc-b7ec-ca75c21fbf40

import Mathlib
import Theorems.hex_f4.hex_bd.Thm_LL_Decomp1528c_theta_ge_half_small
import Theorems.hex_82.hex_7e.Thm_LL_Decomp1528c_theta_ge_half_mid
import Theorems.hex_85.hex_b0.Thm_LL_Decomp1528c_theta_ge_half_large

open Real Finset Chebyshev

namespace Sol_LL_Decomp1528c

open LL_Decomp1528c

theorem theta_ge_half {x : ℝ} (hx : 11 ≤ x) : x / 2 ≤ θ x := by
  have hx0 : 0 ≤ x := by linarith
  have hn11 : 11 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx)
  have hxn : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
  rw [theta_eq_theta_coe_floor]
  have key : ((⌊x⌋₊ : ℝ) + 1) / 2 ≤ θ (⌊x⌋₊ : ℝ) := by
    rcases lt_or_ge ⌊x⌋₊ 1000 with h | h
    · exact theta_ge_half_small _ hn11 h
    rcases lt_or_ge ⌊x⌋₊ (10 ^ 4) with h' | h'
    · exact theta_ge_half_mid _ h h'
    · exact theta_ge_half_large _ h'
  linarith

end Sol_LL_Decomp1528c

open LL_Decomp1528c in
theorem solution {x : ℝ} (hx : 11 ≤ x) : x / 2 ≤ θ x := Sol_LL_Decomp1528c.theta_ge_half hx
