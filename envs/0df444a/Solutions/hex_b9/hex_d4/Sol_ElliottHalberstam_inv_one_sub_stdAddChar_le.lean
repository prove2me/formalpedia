-- Prove2me | solution 1 for ElliottHalberstam.inv_one_sub_stdAddChar_le
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:16:10.458148+00:00
-- url     : https://prove2.me/submissions/374846d3-7df7-4996-b592-2d94a5a67dc0

import Mathlib
import Definitions.hex_b0.hex_db.Def_EH_Decoupling
import Theorems.hex_1d.hex_86.Thm_ElliottHalberstam_four_mul_distInt_le

section
open Finset

namespace ElliottHalberstam

section zmod

variable {q : ℕ} [NeZero q]

theorem stdAddChar_eq_eC (b : ℕ) (m : ℤ) :
    ZMod.stdAddChar (-((b : ZMod q) * (m : ZMod q))) = eC ((m : ℝ) * (-(b : ℝ) / q)) := by
  have h : (-((b : ZMod q) * (m : ZMod q))) = ((-(b * m) : ℤ) : ZMod q) := by push_cast; ring
  rw [h, ZMod.stdAddChar_coe, eC]
  congr 1
  push_cast
  ring

end zmod

end ElliottHalberstam
end

open Finset
open ElliottHalberstam
variable {P : ℕ} [NeZero P]
theorem solution {n : ℕ} (hn0 : 0 < n) (hnP : n < P) :
    ‖(1 - ZMod.stdAddChar (-(n : ZMod P)) : ℂ)⁻¹‖ / P ≤
      1 / 4 * (1 / (n : ℝ) + 1 / ((P - n : ℕ) : ℝ)) := by
  have hP : (0 : ℝ) < P := Nat.cast_pos.2 (NeZero.pos P)
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 hn0
  have hPn : (0 : ℝ) < ((P - n : ℕ) : ℝ) := Nat.cast_pos.2 (by omega)
  have hcast : ((P - n : ℕ) : ℝ) = (P : ℝ) - n := by
    rw [Nat.cast_sub hnP.le]
  have he : (ZMod.stdAddChar (-(n : ZMod P)) : ℂ) = eC (-(n : ℝ) / P) := by
    have h := stdAddChar_eq_eC (q := P) n 1
    simpa using h
  set m : ℝ := min (n : ℝ) ((P : ℝ) - n) with hm
  have hmpos : 0 < m := lt_min hn (by rw [← hcast]; exact hPn)
  -- the distance from `-n/P` to the nearest integer is at least `m / P`
  have hdist : m / P ≤ distInt (-(n : ℝ) / P) := by
    rw [distInt]
    set z : ℤ := round (-(n : ℝ) / P) with hz
    have h1 : -(n : ℝ) / P - z = -((n : ℝ) + z * P) / P := by field_simp; ring
    rw [h1, abs_div, abs_of_pos hP, abs_neg]
    refine div_le_div_of_nonneg_right ?_ hP.le
    rcases le_or_gt 0 z with hz0 | hz0
    · have : (0 : ℝ) ≤ (z : ℝ) * P := mul_nonneg (by exact_mod_cast hz0) hP.le
      rw [abs_of_nonneg (by linarith)]
      exact (min_le_left _ _).trans (by linarith)
    · have hz1 : (z : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hz0
      have : (z : ℝ) * P ≤ -P := by nlinarith
      have hnP' : (n : ℝ) < P := by exact_mod_cast hnP
      rw [abs_of_nonpos (by linarith)]
      exact (min_le_right _ _).trans (by linarith)
  have hnorm : 4 * (m / P) ≤ ‖(1 : ℂ) - eC (-(n : ℝ) / P)‖ := by
    rw [norm_sub_rev]
    exact (mul_le_mul_of_nonneg_left hdist (by norm_num)).trans (four_mul_distInt_le _)
  have hpos : 0 < 4 * (m / P) := by positivity
  rw [he, norm_inv]
  calc ‖(1 : ℂ) - eC (-(n : ℝ) / P)‖⁻¹ / P ≤ (4 * (m / P))⁻¹ / P :=
        div_le_div_of_nonneg_right (inv_anti₀ hpos hnorm) hP.le
    _ = 1 / 4 * (1 / m) := by field_simp
    _ ≤ 1 / 4 * (1 / (n : ℝ) + 1 / ((P - n : ℕ) : ℝ)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        rw [hcast]
        rcases min_choice (n : ℝ) ((P : ℝ) - n) with h | h
        · rw [hm, h]
          have : 0 ≤ 1 / ((P : ℝ) - n) := by rw [← hcast]; positivity
          linarith
        · rw [hm, h]
          have : 0 ≤ 1 / (n : ℝ) := by positivity
          linarith
