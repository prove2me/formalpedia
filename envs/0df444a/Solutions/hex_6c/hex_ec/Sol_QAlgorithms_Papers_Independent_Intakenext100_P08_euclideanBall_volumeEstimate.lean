-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intakenext100.P08.euclideanBall_volumeEstimate
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T11:51:07.591289+00:00
-- url     : https://prove2.me/submissions/6b5ce832-03d0-479b-bbaa-2aca64e8c713

import Definitions.hex_2c.hex_75.Def_QAlgorithms_Papers_Independent_Intakenext100_P08

open MeasureTheory

namespace EuclideanBallVolumeEstimate

lemma pow_le_factorial_mul_exp (k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    x ^ k ≤ (k.factorial : ℝ) * Real.exp x := by
  have h := Real.pow_div_factorial_le_exp x hx k
  have hf : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  rw [div_le_iff₀ hf] at h
  linarith

lemma factorial_mul_sqrt_le_Gamma (k : ℕ) :
    (k.factorial : ℝ) * Real.sqrt ((k : ℝ) + 1 / 2) ≤ Real.Gamma ((k : ℝ) + 1 / 2 + 1) := by
  set x : ℝ := (k : ℝ) + 1 / 2 with hxdef
  have hx : 0 < x := by positivity
  have hconv := Real.Gamma_mul_add_mul_le_rpow_Gamma_mul_rpow_Gamma (s := x) (t := x + 1)
    (a := 1 / 2) (b := 1 / 2) hx (by linarith) (by norm_num) (by norm_num) (by norm_num)
  have hk : (1 / 2 : ℝ) * x + 1 / 2 * (x + 1) = (k : ℝ) + 1 := by rw [hxdef]; ring
  rw [hk, Real.Gamma_nat_eq_factorial, Real.Gamma_add_one hx.ne'] at hconv
  have hG : 0 < Real.Gamma x := Real.Gamma_pos_of_pos hx
  rw [Real.mul_rpow hx.le hG.le, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at hconv
  have hsq : Real.sqrt x * Real.sqrt (Real.Gamma x) * Real.sqrt (Real.Gamma x)
      = Real.sqrt x * Real.Gamma x := by
    rw [mul_assoc, Real.mul_self_sqrt hG.le]
  have hsx : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  calc (k.factorial : ℝ) * Real.sqrt x
      ≤ Real.sqrt x * Real.sqrt (Real.Gamma x) * Real.sqrt (Real.Gamma x) * Real.sqrt x := by
        exact mul_le_mul_of_nonneg_right
          (by nlinarith [Real.sqrt_nonneg (Real.Gamma x)]) hsx.le
    _ = x * Real.Gamma x := by
        rw [hsq, mul_comm (Real.sqrt x * _), ← mul_assoc, Real.mul_self_sqrt hx.le]
    _ = Real.Gamma (x + 1) := (Real.Gamma_add_one hx.ne').symm

lemma rpow_le_Gamma_mul_exp (n : ℕ) (hn : 1 ≤ n) :
    ((n : ℝ) / 2) ^ ((n : ℝ) / 2) ≤ Real.Gamma ((n : ℝ) / 2 + 1) * Real.exp ((n : ℝ) / 2) := by
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
  · have hx : ((2 * k : ℕ) : ℝ) / 2 = (k : ℕ) := by push_cast; ring
    rw [hx, Real.rpow_natCast, Real.Gamma_nat_eq_factorial]
    exact pow_le_factorial_mul_exp k (by positivity)
  · have hx : ((2 * k + 1 : ℕ) : ℝ) / 2 = (k : ℝ) + 1 / 2 := by push_cast; ring
    rw [hx]
    set x : ℝ := (k : ℝ) + 1 / 2 with hxdef
    have hxpos : 0 < x := by positivity
    have hsplit : x ^ x = x ^ k * Real.sqrt x := by
      conv_lhs => rw [hxdef]
      rw [Real.rpow_add hxpos, Real.rpow_natCast, ← Real.sqrt_eq_rpow]
    rw [hsplit]
    have h1 := pow_le_factorial_mul_exp k hxpos.le
    have h2 := factorial_mul_sqrt_le_Gamma k
    rw [← hxdef] at h2
    have hs := Real.sqrt_nonneg x
    have he := Real.exp_pos x
    calc x ^ k * Real.sqrt x ≤ (k.factorial : ℝ) * Real.exp x * Real.sqrt x :=
          mul_le_mul_of_nonneg_right h1 hs
      _ = (k.factorial : ℝ) * Real.sqrt x * Real.exp x := by ring
      _ ≤ Real.Gamma (x + 1) * Real.exp x := mul_le_mul_of_nonneg_right h2 he.le

end EuclideanBallVolumeEstimate

open EuclideanBallVolumeEstimate in
theorem solution (n : ℕ) (hn : 1 ≤ n) :
    QAlgorithms.Papers.Independent.Intakenext100.P08.unitBallVolume n =
        Real.pi ^ ((n : ℝ) / 2) / Real.Gamma ((n : ℝ) / 2 + 1) ∧
    QAlgorithms.Papers.Independent.Intakenext100.P08.unitBallVolume n ≤
        (2 * Real.pi * Real.exp 1 / (n : ℝ)) ^ ((n : ℝ) / 2) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hG : 0 < Real.Gamma ((n : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
  have hpow : Real.sqrt Real.pi ^ n = Real.pi ^ ((n : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul Real.pi_pos.le]
    ring_nf
  have hvol : QAlgorithms.Papers.Independent.Intakenext100.P08.unitBallVolume n =
      Real.pi ^ ((n : ℝ) / 2) / Real.Gamma ((n : ℝ) / 2 + 1) := by
    rw [QAlgorithms.Papers.Independent.Intakenext100.P08.unitBallVolume,
      EuclideanSpace.volume_ball, Fintype.card_fin, ENNReal.ofReal_one, one_pow, one_mul,
      ENNReal.toReal_ofReal (by positivity), hpow]
  refine ⟨hvol, ?_⟩
  rw [hvol]
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  set x : ℝ := (n : ℝ) / 2 with hxdef
  have hxpos : 0 < x := by positivity
  have hbase : 2 * Real.pi * Real.exp 1 / (n : ℝ) = Real.pi * (Real.exp 1 / x) := by
    rw [hxdef]; field_simp
  rw [hbase, Real.mul_rpow Real.pi_pos.le (by positivity), div_le_iff₀ hG,
    Real.div_rpow (Real.exp_pos 1).le hxpos.le, Real.exp_one_rpow]
  have hkey := rpow_le_Gamma_mul_exp n hn
  rw [← hxdef] at hkey
  have hxx : 0 < x ^ x := Real.rpow_pos_of_pos hxpos x
  have hpi : 0 < Real.pi ^ x := Real.rpow_pos_of_pos Real.pi_pos x
  have h1 : 1 ≤ Real.exp x / x ^ x * Real.Gamma (x + 1) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hxx]; linarith
  rw [mul_assoc]; exact le_mul_of_one_le_right hpi.le h1
