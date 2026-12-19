-- Prove2me | solution 1 for ProperEqExtensive.T57.epsHat_doubly_exp
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T19:57:49.392856+00:00
-- url     : https://prove2.me/submissions/f4f5daf7-bbaf-43db-aaac-2846da127626

import Mathlib

namespace ProperEqExtensive.T57

theorem epsHat_doubly_exp' (d : ℕ) (hd : 1 ≤ d) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    ε ^ (2 ^ d + 1) / (8 * ((2 : ℝ) ^ d) ^ 2 * d) ≤ (1 / 2 : ℝ) ^ (2 ^ d + 1) := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ d := one_le_pow₀ (by norm_num)
  have hden : (1 : ℝ) ≤ 8 * ((2 : ℝ) ^ d) ^ 2 * d := by nlinarith
  have hpow : ε ^ (2 ^ d + 1) ≤ (1 / 2 : ℝ) ^ (2 ^ d + 1) :=
    pow_le_pow_left₀ hε0.le hε1 _
  have hnum : 0 ≤ ε ^ (2 ^ d + 1) := (pow_pos hε0 _).le
  calc ε ^ (2 ^ d + 1) / (8 * ((2 : ℝ) ^ d) ^ 2 * d) ≤ ε ^ (2 ^ d + 1) :=
        div_le_self hnum hden
    _ ≤ (1 / 2 : ℝ) ^ (2 ^ d + 1) := hpow

end ProperEqExtensive.T57

theorem solution (d : ℕ) (hd : 1 ≤ d) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    ε ^ (2 ^ d + 1) / (8 * ((2 : ℝ) ^ d) ^ 2 * d) ≤ (1 / 2 : ℝ) ^ (2 ^ d + 1) :=
  ProperEqExtensive.T57.epsHat_doubly_exp' d hd ε hε0 hε1
