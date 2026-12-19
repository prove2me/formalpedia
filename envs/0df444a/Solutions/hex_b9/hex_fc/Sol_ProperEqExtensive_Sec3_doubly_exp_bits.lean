-- Prove2me | solution 1 for ProperEqExtensive.Sec3.doubly_exp_bits
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T19:02:20.057614+00:00
-- url     : https://prove2.me/submissions/f9227dc1-6bcf-418a-9e4a-1cfc253f35bc

import Definitions.hex_86.hex_42.Def_ProperEqExtensive_Hard
import Theorems.hex_cf.hex_bc.Thm_ProperEqExtensive_Sec3_doubly_exp_example

namespace ProperEqExtensive.Sec3

/-- A positive rational at most `2^d / 2^(2^d)` has denominator at least `2^(2^d - d)`. -/
theorem den_lower_of_small (d : ℕ) (q : ℚ) (h0 : 0 < (q : ℝ))
    (h1 : (q : ℝ) ≤ (2 : ℝ) ^ d / (2 : ℝ) ^ (2 ^ d)) : 2 ^ (2 ^ d - d) ≤ q.den := by
  have hq0 : 0 < q := by exact_mod_cast h0
  have hnum : 1 ≤ q.num := Rat.num_pos.mpr hq0
  have hden : (0 : ℝ) < q.den := by exact_mod_cast q.den_pos
  -- 1 / den ≤ q
  have hq : (q : ℝ) = (q.num : ℝ) / q.den := by exact_mod_cast (Rat.num_div_den q).symm
  have h2 : (1 : ℝ) / q.den ≤ q := by
    rw [hq]; apply div_le_div_of_nonneg_right _ hden.le; exact_mod_cast hnum
  have hd : d ≤ 2 ^ d := Nat.lt_two_pow_self.le
  have hsplit : (2 : ℝ) ^ (2 ^ d) = 2 ^ (2 ^ d - d) * 2 ^ d := by
    rw [← pow_add, Nat.sub_add_cancel hd]
  have h3 : (1 : ℝ) / q.den ≤ 1 / 2 ^ (2 ^ d - d) := by
    calc (1 : ℝ) / q.den ≤ (2 : ℝ) ^ d / (2 : ℝ) ^ (2 ^ d) := h2.trans h1
      _ = 1 / 2 ^ (2 ^ d - d) := by
        rw [hsplit]; field_simp
  have h4 : (2 : ℝ) ^ (2 ^ d - d) ≤ q.den := by
    rw [div_le_div_iff₀ hden (by positivity)] at h3; linarith
  exact_mod_cast h4

theorem doubly_exp_bits' (d : ℕ) (x : Fin (d + 1) → ℝ)
    (hx : IsEpsProperBRVert (Finset.univ.image (fun b : Fin (d + 1) → Bool => hcVec b))
      (fun i => -(2 : ℝ) ^ (i : ℕ)) (1 / 2) x) (q : ℚ) (hq : x (Fin.last d) = q) :
    2 ^ (2 ^ d - d) ≤ q.den := by
  obtain ⟨h0, h1⟩ := doubly_exp_example d x hx
  rw [hq] at h0 h1
  exact den_lower_of_small d q h0 h1

end ProperEqExtensive.Sec3

theorem solution (d : ℕ) (x : Fin (d + 1) → ℝ)
    (hx : ProperEqExtensive.IsEpsProperBRVert
      (Finset.univ.image (fun b : Fin (d + 1) → Bool => ProperEqExtensive.hcVec b))
      (fun i => -(2 : ℝ) ^ (i : ℕ)) (1 / 2) x) (q : ℚ) (hq : x (Fin.last d) = q) :
    2 ^ (2 ^ d - d) ≤ q.den :=
  ProperEqExtensive.Sec3.doubly_exp_bits' d x hx q hq
