-- Prove2me | solution 1 for ChoresWMMS.ELB.weight_strict_decrease
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T05:02:53.706884+00:00
-- url     : https://prove2.me/submissions/b1711869-d111-4c9b-a6cf-f4892120b899

import Definitions.hex_7f.hex_01.Def_ChoresWMMS_ELowerBound

open ChoresWMMS.ELB

theorem solution (t : ℕ) (ht : 2 ≤ t) (K : ℕ) (x y : Node K) (hxy : (x.1 : ℕ) < (y.1 : ℕ)) :
    weight t y < weight t x := by
  have ht0 : (0 : ℝ) < t := by exact_mod_cast (show 0 < t by omega)
  have hg1 : 1 < g t := by
    unfold g
    have : (0:ℝ) < 1 / t := by positivity
    linarith
  have hg2 : g t < 2 := by
    unfold g
    have : (1 : ℝ) / t < 1 := by rw [div_lt_one ht0]; exact_mod_cast (show 1 < t by omega)
    linarith
  set a := (x.1 : ℕ) with ha
  set b := (y.1 : ℕ) with hb
  have hyb : b ≠ 0 := by omega
  unfold weight
  rw [if_neg (show (y.1 : ℕ) ≠ 0 from hyb)]
  by_cases ha0 : (x.1 : ℕ) = 0
  · rw [if_pos ha0]
    -- g^(b-1)/2^b ≤ 2^(b-1)/2^b = 1/2 < t
    have h1 : g t ^ (b - 1) ≤ 2 ^ (b - 1) := pow_le_pow_left₀ (by linarith) hg2.le _
    have h2 : (2:ℝ) ^ b = 2 * 2 ^ (b - 1) := by
      rw [← pow_succ']; congr 1; omega
    rw [div_lt_iff₀ (by positivity), h2]
    have : (1:ℝ) ≤ t := by exact_mod_cast (show 1 ≤ t by omega)
    have hp : (0:ℝ) < 2 ^ (b - 1) := by positivity
    nlinarith
  · rw [if_neg ha0]
    obtain ⟨d, hd⟩ : ∃ d, b = a + d := ⟨b - a, by omega⟩
    have hd0 : 0 < d := by omega
    have e1 : g t ^ (b - 1) = g t ^ (a - 1) * g t ^ d := by
      rw [← pow_add]; congr 1; omega
    have e2 : (2:ℝ) ^ b = 2 ^ a * 2 ^ d := by rw [hd, pow_add]
    rw [e1, e2, div_lt_div_iff₀ (by positivity) (by positivity)]
    have hlt : g t ^ d < 2 ^ d := pow_lt_pow_left₀ hg2 (by linarith) hd0.ne'
    have hp1 : (0:ℝ) < g t ^ (a - 1) := by positivity
    have hp2 : (0:ℝ) < 2 ^ a := by positivity
    have := mul_lt_mul_of_pos_left hlt (mul_pos hp1 hp2)
    nlinarith
