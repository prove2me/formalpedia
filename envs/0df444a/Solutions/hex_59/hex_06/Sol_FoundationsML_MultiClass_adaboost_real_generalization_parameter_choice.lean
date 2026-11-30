-- Prove2me | solution 1 for FoundationsML.MultiClass.adaboost_real_generalization_parameter_choice
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T17:14:51.382532+00:00
-- url     : https://prove2.me/submissions/6161b59d-718d-43f5-b629-504556f3daf5

import Mathlib

theorem solution (m d : ℕ) (hd : 1 ≤ d) (hdm : d ≤ m) (θ : ℝ) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    let ε : ℝ := 16 * Real.sqrt (Real.log (2 / δ) / (8 * m) +
      2 * d / (m * θ ^ 2) * Real.log (8 * Real.exp 1 * m / d) * Real.log (Real.exp 1 * m / d))
    2 * (8 * Real.exp 1 * m / (θ * d)) ^ (32 * d / θ ^ 2 * Real.log (16 / ε)) *
      Real.exp (-(ε ^ 2 * m / 32)) ≤ δ := by
  intro ε
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hdmR : (d : ℝ) ≤ m := by exact_mod_cast hdm
  have hd0 : (0 : ℝ) < d := by linarith
  have hm0 : (0 : ℝ) < m := by linarith
  have he : (1 : ℝ) < Real.exp 1 := by
    have := Real.add_one_lt_exp (one_ne_zero); linarith
  have he2 : (2 : ℝ) < Real.exp 1 := by
    have := Real.add_one_lt_exp (one_ne_zero); linarith [Real.exp_one_gt_d9]
  set c := Real.log (Real.exp 1 * m / d) with hc
  set a := Real.log (8 * Real.exp 1 * m / d) with ha
  have hmd : 1 ≤ (m : ℝ) / d := by rw [le_div_iff₀ hd0]; linarith
  have hc1 : 1 ≤ c := by
    rw [hc, mul_div_assoc, Real.log_mul (by positivity) (by positivity), Real.log_exp]
    linarith [Real.log_nonneg hmd]
  have hac : c ≤ a := by
    rw [ha, hc]; apply Real.log_le_log (by positivity)
    rw [mul_div_assoc, mul_div_assoc]
    nlinarith [show 0 < Real.exp 1 * (m / d) by positivity]
  set A := Real.log (2 / δ) / (8 * m) with hA
  have hA0 : 0 ≤ A := by
    apply div_nonneg _ (by positivity)
    apply Real.log_nonneg; rw [le_div_iff₀ hδ0]; linarith
  set X := A + 2 * d / (m * θ ^ 2) * a * c with hX
  have hX0 : 2 * d / (m * θ ^ 2) ≤ X := by
    have h1 : 2 * d / (m * θ ^ 2) ≤ 2 * d / (m * θ ^ 2) * a * c := by
      have : 1 ≤ a * c := by nlinarith
      have hp : 0 ≤ 2 * d / (m * θ ^ 2) := by positivity
      nlinarith
    linarith
  have hXpos : 0 < X := lt_of_lt_of_le (by positivity) hX0
  have hε : ε = 16 * Real.sqrt X := rfl
  have hε2 : ε ^ 2 = 256 * X := by
    rw [hε, mul_pow, Real.sq_sqrt hXpos.le]; norm_num
  have hlog16 : Real.log (16 / ε) = -(Real.log X) / 2 := by
    rw [hε, div_mul_eq_div_div, div_self (by norm_num : (16:ℝ) ≠ 0), one_div, Real.log_inv,
      Real.log_sqrt hXpos.le]
    ring
  -- key inequality
  set L := Real.log (8 * Real.exp 1 * m / (θ * d)) with hL
  have hLeq : L = a - Real.log θ := by
    rw [hL, ha, mul_comm θ, ← div_div, Real.log_div (by positivity) hθ0.ne']
  have hlogθ : Real.log θ ≤ 0 := Real.log_nonpos hθ0.le hθ1
  have ha0 : 0 < a := by linarith
  have hL0 : 0 < L := by rw [hLeq]; linarith
  have hnegX : -Real.log X ≤ Real.log (m * θ ^ 2 / (2 * d)) := by
    have := Real.log_le_log (by positivity) hX0
    rw [show m * θ ^ 2 / (2 * d) = (2 * d / (m * θ ^ 2))⁻¹ by field_simp, Real.log_inv]
    linarith
  have hb : Real.log (m * θ ^ 2 / (2 * d)) = Real.log (m / (2 * d)) + 2 * Real.log θ := by
    rw [show (m : ℝ) * θ ^ 2 / (2 * d) = m / (2 * d) * θ ^ 2 by ring,
      Real.log_mul (by positivity) (by positivity), Real.log_pow]; push_cast; ring
  have hbc : Real.log (m / (2 * d)) ≤ c := by
    rw [hc]; apply Real.log_le_log (by positivity)
    rw [div_le_div_iff₀ (by positivity) hd0]; nlinarith [mul_pos hm0 hd0, he]
  have hba : Real.log (m / (2 * d)) ≤ a := le_trans hbc hac
  have hkey : L * (-Real.log X) ≤ a * c := by
    calc L * (-Real.log X) ≤ L * Real.log (m * θ ^ 2 / (2 * d)) :=
          mul_le_mul_of_nonneg_left hnegX hL0.le
      _ = (a - Real.log θ) * (Real.log (m / (2 * d)) + 2 * Real.log θ) := by rw [hLeq, hb]
      _ ≤ a * Real.log (m / (2 * d)) := by nlinarith
      _ ≤ a * c := mul_le_mul_of_nonneg_left hbc ha0.le
  -- assemble
  have hrp : (8 * Real.exp 1 * m / (θ * d)) ^ (32 * d / θ ^ 2 * Real.log (16 / ε)) =
      Real.exp (L * (32 * d / θ ^ 2 * Real.log (16 / ε))) := by
    rw [Real.rpow_def_of_pos (by positivity)]
  rw [hrp, mul_assoc, ← Real.exp_add]
  have hexp : L * (32 * d / θ ^ 2 * Real.log (16 / ε)) + -(ε ^ 2 * m / 32) ≤
      Real.log (δ / 2) := by
    rw [hlog16, hε2, hX, hA]
    have hdθ : 0 < 16 * d / θ ^ 2 := by positivity
    have h8 : 256 * (Real.log (2 / δ) / (8 * m) + 2 * d / (m * θ ^ 2) * a * c) * m / 32 =
        Real.log (2 / δ) + 16 * d / θ ^ 2 * (a * c) := by field_simp; ring
    rw [h8, show Real.log (δ / 2) = -Real.log (2 / δ) by
      rw [← Real.log_inv, inv_div]]
    have : L * (32 * d / θ ^ 2 * (-Real.log X / 2)) = 16 * d / θ ^ 2 * (L * (-Real.log X)) := by
      ring
    rw [hX, hA] at this
    rw [this]
    nlinarith [mul_le_mul_of_nonneg_left hkey hdθ.le]
  calc 2 * Real.exp (L * (32 * d / θ ^ 2 * Real.log (16 / ε)) + -(ε ^ 2 * m / 32))
      ≤ 2 * Real.exp (Real.log (δ / 2)) := by gcongr
    _ = δ := by rw [Real.exp_log (by positivity)]; ring
