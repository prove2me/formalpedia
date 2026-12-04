-- Prove2me | solution 1 for PIRLB.subkey_occupancy_exponent
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-03T16:45:12.421651+00:00
-- url     : https://prove2.me/submissions/092df54d-250a-4f2d-9f25-622c039df71f

import Mathlib

private theorem occupancy_scalar (r : ℝ) (hl : 2 ≤ r) (hu : r ≤ 7/3) :
    1 + Real.exp (-r) ≤ (2 : ℝ) ^ (1/2 - 3*r/20) := by
  let b := 1/2 - 3*r/20
  have hb : 0 ≤ b := by dsimp [b]; linarith
  have hprod : 1/5 ≤ (r-1)*b := by
    dsimp [b]
    nlinarith [mul_nonneg (show 0 ≤ r-2 by linarith) (show 0 ≤ 7/20-3*r/20 by linarith)]
  have he2 : (7.28 : ℝ) < Real.exp 2 := by
    rw [show (2:ℝ) = 1+1 by norm_num, Real.exp_add]
    nlinarith [Real.exp_one_gt_d9, sq_nonneg (Real.exp 1 - 2.7)]
  have hlog : (0.69:ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hconst : 5 ≤ Real.exp 2 * Real.log 2 :=
    le_trans (by norm_num : (5:ℝ) ≤ 7.28 * 0.69)
      (mul_le_mul he2.le hlog.le (by norm_num) (Real.exp_pos _).le)
  have hexp : Real.exp 2 * (r-1) ≤ Real.exp r := by
    calc
      _ ≤ Real.exp 2 * Real.exp (r-2) :=
        mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (r-2)]) (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have hone : 1 ≤ Real.exp r * (Real.log 2 * b) := by
    calc
      (1:ℝ) = 5*(1/5) := by norm_num
      _ ≤ (Real.exp 2 * Real.log 2) * ((r-1)*b) :=
        mul_le_mul hconst hprod (by norm_num) (by positivity)
      _ = (Real.exp 2 * (r-1)) * (Real.log 2 * b) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hexp (mul_nonneg (by positivity) hb)
  have hinv : Real.exp (-r) ≤ Real.log 2 * b := by
    rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos r)]
    linarith only [hone]
  change 1 + Real.exp (-r) ≤ (2 : ℝ) ^ b
  rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith [Real.add_one_le_exp (Real.log 2 * b)]

theorem solution {n k t : ℕ} (hn : 0 < n) (hk : 0 < k)
    (ht : 2 * t ≤ n) (hkn : (k : ℝ) ≤ (n : ℝ) / 3) :
    ∃ m : ℕ, 0 < m ∧
      (2 : ℝ) ^ t * ((1 + Real.exp (-((m : ℝ) * k / n))) / 2) ^ n ≤
        ((2 : ℝ) ^ (-(0.15 * (k : ℝ)))) ^ m := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have ht' : 2 * (t:ℝ) ≤ n := by exact_mod_cast ht
  let m := ⌈2 * (n:ℝ) / k⌉₊
  have hml := Nat.le_ceil (2 * (n:ℝ) / k)
  have hmu := Nat.ceil_lt_add_one (show (0:ℝ) ≤ 2 * n / k by positivity)
  change 2 * (n:ℝ) / k ≤ (m:ℝ) at hml
  change (m:ℝ) < 2 * (n:ℝ) / k + 1 at hmu
  have hm' : (0:ℝ) < m := lt_of_lt_of_le (by positivity) hml
  refine ⟨m, by exact_mod_cast hm', ?_⟩
  let r := (m:ℝ) * k / n
  have hr : r * n = (m:ℝ)*k := by dsimp [r]; field_simp
  have hrlo : 2 ≤ r := by
    apply (le_div_iff₀ hn').2
    linarith [(div_le_iff₀ hk').1 hml]
  have hrhi : r ≤ 7/3 := by
    apply (div_le_iff₀ hn').2
    have hsub : (m:ℝ)-1 < 2*n/k := by linarith
    nlinarith [(lt_div_iff₀ hk').1 hsub]
  have hbase : (1 + Real.exp (-r))/2 ≤ (2:ℝ) ^ (1/2-3*r/20-1) := by
    rw [Real.rpow_sub (by norm_num : (0:ℝ)<2), Real.rpow_one]
    exact div_le_div_of_nonneg_right (occupancy_scalar r hrlo hrhi) (by norm_num)
  calc
    _ ≤ (2:ℝ)^t * ((2:ℝ) ^ (1/2-3*r/20-1))^n := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact pow_le_pow_left₀ (by positivity) hbase n
    _ = (2:ℝ) ^ ((t:ℝ)+(1/2-3*r/20-1)*n) := by
      rw [Real.rpow_add (by norm_num : (0:ℝ)<2), Real.rpow_mul (by norm_num : (0:ℝ)≤2)]
      simp only [Real.rpow_natCast]
    _ ≤ (2:ℝ) ^ ((-(0.15*(k:ℝ)))*(m:ℝ)) := by
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      nlinarith only [hr, ht']
    _ = _ := by rw [Real.rpow_mul (by norm_num : (0:ℝ)≤2), Real.rpow_natCast]
