-- Prove2me | solution 1 for UntelegraphableEnc.corollary_13
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T09:43:40.803765+00:00
-- url     : https://prove2.me/submissions/a3fdb81a-66a0-427d-97ee-c2f67a848d04
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Theorems.hex_82.hex_b3.Thm_UntelegraphableEnc_proposition_11

open Matrix MeasureTheory
open scoped ComplexOrder

namespace W81c

open Real

/-- `c_n = C(2n,n)/4^n` satisfies `c_n^2 · (2n+1) · W_n = 1` (Wallis product `W_n`). -/
lemma cb_sq_W (n : ℕ) :
    (((2 * n).choose n : ℝ) / 4 ^ n) ^ 2 * ((2 * n + 1) * Real.Wallis.W n) = 1 := by
  rw [Real.Wallis.W_eq_factorial_ratio]
  have hfac : ((2 * n).factorial : ℝ) = ((2 * n).choose n : ℝ) * (n.factorial : ℝ) * (n.factorial : ℝ) := by
    have h := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)
    rw [show 2 * n - n = n by omega] at h
    exact_mod_cast h.symm
  rw [hfac]
  have h1 : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have h2 : (0 : ℝ) < ((2 * n).choose n : ℝ) := by
    exact_mod_cast Nat.choose_pos (show n ≤ 2 * n by omega)
  have h3 : (0 : ℝ) < 2 * n + 1 := by positivity
  rw [show (2 : ℝ) ^ (4 * n) = (4 : ℝ) ^ n * 4 ^ n by
    rw [← mul_pow, pow_mul]; norm_num]
  field_simp

lemma cb_bounds (n : ℕ) (hn : 1 ≤ n) :
    ((2 * n).choose n : ℝ) / 4 ^ n ≤ 1 / Real.sqrt (Real.pi * n) ∧
      1 / Real.sqrt (Real.pi * n) - ((2 * n).choose n : ℝ) / 4 ^ n ≤
        1 / (2 * Real.sqrt Real.pi * (n : ℝ) * Real.sqrt n) := by
  set c : ℝ := ((2 * n).choose n : ℝ) / 4 ^ n with hc
  have hc0 : 0 ≤ c := by positivity
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hpi := Real.pi_pos
  have hW := cb_sq_W n
  rw [← hc] at hW
  have hWpos := Real.Wallis.W_pos n
  have hWle := Real.Wallis.W_le n
  have hleW := Real.Wallis.le_W n
  have h2n : (0 : ℝ) < 2 * n + 1 := by positivity
  -- c^2 = 1 / ((2n+1) W)
  have hcsq : c ^ 2 = 1 / ((2 * n + 1) * Real.Wallis.W n) := by
    field_simp; linarith
  set s : ℝ := 1 / Real.sqrt (Real.pi * n) with hs
  have hspos : 0 < s := by positivity
  have hssq : s ^ 2 = 1 / (Real.pi * n) := by
    rw [hs, div_pow, Real.sq_sqrt (by positivity)]; ring
  -- upper: c^2 ≤ s^2
  have hup : c ^ 2 ≤ s ^ 2 := by
    rw [hcsq, hssq]
    have : ((2 : ℝ) * n + 1) / (2 * n + 2) * (Real.pi / 2) * (2 * n + 1) ≤
        Real.Wallis.W n * (2 * n + 1) := by nlinarith
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have key : Real.pi * n ≤ (2 * n + 1) * (((2 : ℝ) * n + 1) / (2 * n + 2) * (Real.pi / 2)) := by
      rw [show (2 * (n : ℝ) + 1) * ((2 * n + 1) / (2 * n + 2) * (Real.pi / 2)) =
        Real.pi * ((2 * n + 1) ^ 2 / (4 * n + 4)) by field_simp; ring]
      apply mul_le_mul_of_nonneg_left _ hpi.le
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    nlinarith
  have hcs : c ≤ s := by
    nlinarith [sq_nonneg (c - s), sq_nonneg (c + s)]
  -- lower: s^2 - c^2 ≤ 1/(π n (2n+1))
  have hlow : s ^ 2 - c ^ 2 ≤ 1 / (Real.pi * n * (2 * n + 1)) := by
    rw [hcsq, hssq]
    have hc2 : 1 / ((2 * (n : ℝ) + 1) * (Real.pi / 2)) ≤ 1 / ((2 * n + 1) * Real.Wallis.W n) := by
      apply one_div_le_one_div_of_le (by positivity)
      exact mul_le_mul_of_nonneg_left hWle h2n.le
    have : 1 / (Real.pi * n) - 1 / ((2 * (n : ℝ) + 1) * (Real.pi / 2)) =
        1 / (Real.pi * n * (2 * n + 1)) := by
      field_simp; ring
    linarith
  refine ⟨hcs, ?_⟩
  have hsc : s - c ≤ (s ^ 2 - c ^ 2) / s := by
    rw [le_div_iff₀ hspos]
    nlinarith
  have hsqrt_n : Real.sqrt (Real.pi * n) = Real.sqrt Real.pi * Real.sqrt n :=
    Real.sqrt_mul hpi.le _
  have hsn : 0 < Real.sqrt n := Real.sqrt_pos.mpr hnpos
  have hsp : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr hpi
  calc s - c ≤ (s ^ 2 - c ^ 2) / s := hsc
    _ ≤ (1 / (Real.pi * n * (2 * n + 1))) / s := by
        apply div_le_div_of_nonneg_right hlow hspos.le
    _ = Real.sqrt (Real.pi * n) / (Real.pi * n * (2 * n + 1)) := by
        rw [hs]; field_simp
    _ ≤ 1 / (2 * Real.sqrt Real.pi * (n : ℝ) * Real.sqrt n) := by
        rw [hsqrt_n, div_le_div_iff₀ (by positivity) (by positivity)]
        have hpi' : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt hpi.le
        have hn' : Real.sqrt n ^ 2 = n := Real.sq_sqrt hnpos.le
        have e : Real.sqrt Real.pi * Real.sqrt n * (2 * Real.sqrt Real.pi * (n : ℝ) * Real.sqrt n) =
            2 * n * (Real.sqrt Real.pi ^ 2 * Real.sqrt n ^ 2) := by ring
        rw [e, hpi', hn']
        nlinarith

end W81c

open UntelegraphableEnc in
theorem solution : ∃ C : ℝ, ∀ r : ℕ, 1 ≤ r →
    |cloningProb (pairwiseAttack r 2 0 1) - 1 / 2 - 1 / Real.sqrt (2 * Real.pi * (2 * r : ℝ))| ≤
      C / (2 * r : ℝ) ^ (3 / 2 : ℝ) := by
  refine ⟨1, fun r hr => ?_⟩
  rw [(proposition_11 r hr).2]
  obtain ⟨h1, h2⟩ := W81c.cb_bounds r hr
  have hrpos : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have hpi := Real.pi_pos
  have hsp : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr hpi
  have hsr : 0 < Real.sqrt r := Real.sqrt_pos.mpr hrpos
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  set c : ℝ := ((2 * r).choose r : ℝ) / 4 ^ r with hc
  set s : ℝ := 1 / Real.sqrt (Real.pi * r) with hs
  have e1 : ((2 * r).choose r : ℝ) / 2 ^ (2 * r + 1) = c / 2 := by
    rw [hc, pow_succ, pow_mul]; norm_num; ring
  have e2 : 1 / Real.sqrt (2 * Real.pi * (2 * r : ℝ)) = s / 2 := by
    rw [hs, show 2 * Real.pi * (2 * r : ℝ) = 2 ^ 2 * (Real.pi * r) by ring,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    field_simp
  have e3 : (2 * r : ℝ) ^ (3 / 2 : ℝ) = 2 * Real.sqrt 2 * (r * Real.sqrt r) := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (by positivity), Real.rpow_one,
      ← Real.sqrt_eq_rpow, Real.sqrt_mul (by norm_num)]
    ring
  rw [e1, e2, e3, show 1 / 2 + c / 2 - 1 / 2 - s / 2 = -((s - c) / 2) by ring, abs_neg,
    abs_of_nonneg (by linarith)]
  calc (s - c) / 2 ≤ (1 / (2 * Real.sqrt Real.pi * (r : ℝ) * Real.sqrt r)) / 2 := by linarith
    _ ≤ 1 / (2 * Real.sqrt 2 * (r * Real.sqrt r)) := by
        rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
        have hlt : Real.sqrt 2 ≤ 2 * Real.sqrt Real.pi := by
          have h2 : Real.sqrt 2 ≤ Real.sqrt Real.pi :=
            Real.sqrt_le_sqrt (by linarith [Real.pi_gt_three])
          linarith
        nlinarith [mul_pos hrpos hsr]
