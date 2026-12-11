-- Prove2me | solution 1 for Prove2MeHanSabagRationalTwoModeGap.open_gain_family
-- status  : ACCEPTED   (prove)
-- author  : @ichxorya
-- created : 2026-12-11T15:59:23.606994+00:00
-- url     : https://prove2.me/submissions/4ac155a4-7452-4446-9017-cd8a61eb94d3

import Mathlib
import Definitions.hex_da.hex_bd.Def_Prove2MeHanSabagRationalTwoModeGap

open Prove2MeHanSabagRationalTwoModeGap

lemma hsg_form (h p : Vec) (γ : Mat) (v : Vec) :
    ∑ i : Fin 2, ∑ j : Fin 2, v i * lyapunov h p γ i j * v j =
      v 0 * (γ 0 0 * γ 0 0 * (4/5*(4/5) - (1 + h 0 ^ 2 * p 0)⁻¹) / (1 - 4/5*(4/5)) +
              γ 1 0 * γ 1 0 * (4/5*(4/5) - (1 + h 1 ^ 2 * p 1)⁻¹) / (1 - 4/5*(4/5))) * v 0 +
      v 0 * (γ 0 0 * γ 0 1 * (4/5*(3/5) - (1 + h 0 ^ 2 * p 0)⁻¹) / (1 - 4/5*(3/5)) +
              γ 1 0 * γ 1 1 * (4/5*(3/5) - (1 + h 1 ^ 2 * p 1)⁻¹) / (1 - 4/5*(3/5))) * v 1 +
      (v 1 * (γ 0 1 * γ 0 0 * (3/5*(4/5) - (1 + h 0 ^ 2 * p 0)⁻¹) / (1 - 3/5*(4/5)) +
              γ 1 1 * γ 1 0 * (3/5*(4/5) - (1 + h 1 ^ 2 * p 1)⁻¹) / (1 - 3/5*(4/5))) * v 0 +
      v 1 * (γ 0 1 * γ 0 1 * (3/5*(3/5) - (1 + h 0 ^ 2 * p 0)⁻¹) / (1 - 3/5*(3/5)) +
              γ 1 1 * γ 1 1 * (3/5*(3/5) - (1 + h 1 ^ 2 * p 1)⁻¹) / (1 - 3/5*(3/5))) * v 1) := by
  simp only [Fin.sum_univ_two, lyapunov, stable]
  simp

lemma hsg_witness (h : ℝ) (hp : 0 < h) : Feasible (gains h) (witnessPower h) witnessEncoder := by
  refine ⟨?_, ?_⟩
  · intro i; fin_cases i <;> simp [witnessPower] <;> positivity
  · intro v hv
    rw [hsg_form]
    have e0 : (1 + gains h 0 ^ 2 * witnessPower h 0)⁻¹ = 27/100 := by
      simp [gains, witnessPower]; field_simp; norm_num
    have e1 : (1 + gains h 1 ^ 2 * witnessPower h 1)⁻¹ = 17/20 := by
      simp [gains, witnessPower]; norm_num
    rw [e0, e1]
    simp [witnessEncoder]
    have : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
      by_contra hc; push Not at hc; exact hv (funext fun i => by fin_cases i <;> simp [hc.1, hc.2])
    rcases this with h0 | h1
    · have := pow_pos (abs_pos.2 h0) 2
      nlinarith [sq_nonneg (v 1), sq_abs (v 0)]
    · have := pow_pos (abs_pos.2 h1) 2
      nlinarith [sq_nonneg (v 0), sq_abs (v 1)]

lemma hsg_inv {x c : ℝ} (hx : 0 ≤ x) (hc : 0 < c) (h : (1 + x)⁻¹ < c) : 1 / c - 1 < x := by
  have := (inv_lt_comm₀ (by positivity) hc).1 h
  rw [one_div]; linarith

lemma hsg_ne_of {v : Vec} (h0 : v 0 ≠ 0) : v ≠ 0 := fun e => h0 (by simp [e])
lemma hsg_ne_of' {v : Vec} (h1 : v 1 ≠ 0) : v ≠ 0 := fun e => h1 (by simp [e])

lemma hsg_lower (h : ℝ) (hp : 0 < h) (p : Vec) (γ : Mat) (hF : Feasible (gains h) p γ)
    (hS : Sparse γ) :
    min (min (481/(144*h^2)) (481/144)) (min (16/9) (16/(9*h^2)+9/16)) < power p := by
  obtain ⟨hpn, hF⟩ := hF
  have hp0 := hpn 0
  have hp1 := hpn 1
  have hpow : power p = p 0 + p 1 := by simp [power, Fin.sum_univ_two]
  rw [hpow]
  have hx0 : 0 ≤ h ^ 2 * p 0 := by positivity
  obtain ⟨i0, hi0, hu0⟩ := hS 0
  obtain ⟨i1, hi1, hu1⟩ := hS 1
  have T1 : ∀ x : ℝ, 481/144 < x → x = h^2 * p 0 → 481/(144*h^2) < p 0 := by
    intro x hx e; rw [div_lt_iff₀ (by positivity)]; nlinarith
  have T4 : ∀ x : ℝ, 16/9 < x → x = h^2 * p 0 → 16/(9*h^2) < p 0 := by
    intro x hx e; rw [div_lt_iff₀ (by positivity)]; nlinarith
  fin_cases i0 <;> fin_cases i1 <;> simp at hi0 hi1
  · -- both columns use row 0
    have g10 : γ 1 0 = 0 := by by_contra hc; exact absurd (hu0 1 hc) (by decide)
    have g11 : γ 1 1 = 0 := by by_contra hc; exact absurd (hu1 1 hc) (by decide)
    have := hF ![27 * γ 0 1, -64 * γ 0 0] (hsg_ne_of (by simp [hi1]))
    rw [hsg_form] at this
    simp only [gains, one_pow, one_mul, g10, g11, Matrix.cons_val_zero, Matrix.cons_val_one] at this
    have key : 0 < (γ 0 0 * γ 0 1) ^ 2 * (5328/13 - 23125/13 * (1 + h ^ 2 * p 0)⁻¹) := by
      convert this using 1; ring
    have hpos : 0 < (γ 0 0 * γ 0 1) ^ 2 := by positivity
    have hq : (1 + h ^ 2 * p 0)⁻¹ < 144/625 := by
      have := (pos_iff_pos_of_mul_pos key).1 hpos; linarith
    have := hsg_inv hx0 (by norm_num) hq
    have := T1 _ (by norm_num at this ⊢; linarith) rfl
    have := min_le_left (min (481/(144*h^2)) (481/144)) (min (16/9) (16/(9*h^2)+9/16))
    have := min_le_left (481/(144*h^2)) (481/144)
    linarith
  · -- column 0 row 0, column 1 row 1
    have g10 : γ 1 0 = 0 := by by_contra hc; exact absurd (hu0 1 hc) (by decide)
    have g01 : γ 0 1 = 0 := by by_contra hc; exact absurd (hu1 0 hc) (by decide)
    have a := hF ![0, 1] (hsg_ne_of' (by simp))
    rw [hsg_form] at a
    simp only [gains, one_pow, one_mul, g10, g01, Matrix.cons_val_zero, Matrix.cons_val_one] at a
    have key : 0 < (γ 1 1) ^ 2 * (25/16 * (9/25 - (1 + p 1)⁻¹)) := by convert a using 1; ring
    have hq : (1 + p 1)⁻¹ < 9/25 := by
      have := (pos_iff_pos_of_mul_pos key).1 (by positivity); linarith
    have e := hsg_inv hp1 (by norm_num) hq
    have := min_le_right (min (481/(144*h^2)) (481/144)) (min (16/9) (16/(9*h^2)+9/16))
    have := min_le_left (16/9 : ℝ) (16/(9*h^2)+9/16)
    norm_num at e
    linarith
  · -- column 0 row 1, column 1 row 0
    have g00 : γ 0 0 = 0 := by by_contra hc; exact absurd (hu0 0 hc) (by decide)
    have g11 : γ 1 1 = 0 := by by_contra hc; exact absurd (hu1 1 hc) (by decide)
    have a := hF ![1, 0] (hsg_ne_of (by simp))
    rw [hsg_form] at a
    simp only [gains, one_pow, one_mul, g00, g11, Matrix.cons_val_zero, Matrix.cons_val_one] at a
    have key : 0 < (γ 1 0) ^ 2 * (25/9 * (16/25 - (1 + p 1)⁻¹)) := by convert a using 1; ring
    have hq : (1 + p 1)⁻¹ < 16/25 := by
      have := (pos_iff_pos_of_mul_pos key).1 (by positivity); linarith
    have b := hF ![0, 1] (hsg_ne_of' (by simp))
    rw [hsg_form] at b
    simp only [gains, one_pow, one_mul, g00, g11, Matrix.cons_val_zero, Matrix.cons_val_one] at b
    have key' : 0 < (γ 0 1) ^ 2 * (25/16 * (9/25 - (1 + h ^ 2 * p 0)⁻¹)) := by convert b using 1; ring
    have hq' : (1 + h ^ 2 * p 0)⁻¹ < 9/25 := by
      have := (pos_iff_pos_of_mul_pos key').1 (by positivity); linarith
    have e1 := hsg_inv hp1 (by norm_num) hq
    have e0 := hsg_inv hx0 (by norm_num) hq'
    have := T4 _ (by norm_num at e0 ⊢; linarith) rfl
    have := min_le_right (min (481/(144*h^2)) (481/144)) (min (16/9) (16/(9*h^2)+9/16))
    have := min_le_right (16/9 : ℝ) (16/(9*h^2)+9/16)
    norm_num at e1
    linarith
  · -- both columns use row 1
    have g00 : γ 0 0 = 0 := by by_contra hc; exact absurd (hu0 0 hc) (by decide)
    have g01 : γ 0 1 = 0 := by by_contra hc; exact absurd (hu1 0 hc) (by decide)
    have := hF ![27 * γ 1 1, -64 * γ 1 0] (hsg_ne_of (by simp [hi1]))
    rw [hsg_form] at this
    simp only [gains, one_pow, one_mul, g00, g01, Matrix.cons_val_zero, Matrix.cons_val_one] at this
    have key : 0 < (γ 1 0 * γ 1 1) ^ 2 * (5328/13 - 23125/13 * (1 + p 1)⁻¹) := by
      convert this using 1; ring
    have hpos : 0 < (γ 1 0 * γ 1 1) ^ 2 := by positivity
    have hq : (1 + p 1)⁻¹ < 144/625 := by
      have := (pos_iff_pos_of_mul_pos key).1 hpos; linarith
    have e := hsg_inv hp1 (by norm_num) hq
    have := min_le_left (min (481/(144*h^2)) (481/144)) (min (16/9) (16/(9*h^2)+9/16))
    have := min_le_right (481/(144*h^2)) (481/144)
    norm_num at e
    linarith

lemma hsg_nonempty (h : ℝ) (hp : 0 < h) :
    Feasible (gains h) ![100 / h ^ 2, 100] ![![1, 0], ![0, 1]] ∧ Sparse ![![1, 0], ![0, 1]] := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro i; fin_cases i <;> simp <;> positivity
  · intro v hv
    rw [hsg_form]
    have e0 : (1 + gains h 0 ^ 2 * (![100 / h ^ 2, 100] : Vec) 0)⁻¹ = 1/101 := by
      simp [gains]; field_simp; norm_num
    rw [e0]
    simp [gains]
    have : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
      by_contra hc; push Not at hc; exact hv (funext fun i => by fin_cases i <;> simp [hc.1, hc.2])
    rcases this with h0 | h1
    · have := pow_pos (abs_pos.2 h0) 2
      nlinarith [sq_nonneg (v 1), sq_abs (v 0)]
    · have := pow_pos (abs_pos.2 h1) 2
      nlinarith [sq_nonneg (v 0), sq_abs (v 1)]
  · intro j; fin_cases j
    · refine ⟨0, by simp, fun y hy => ?_⟩; fin_cases y <;> simp_all
    · refine ⟨1, by simp, fun y hy => ?_⟩; fin_cases y <;> simp_all

theorem solution (h : ℝ) (hp : 0 < h) (hl : (1360 : ℝ)/567 < h^2) (hu : h^2 < (4675 : ℝ)/1296) :
    Feasible (gains h) (witnessPower h) witnessEncoder ∧
    power (witnessPower h) < sInf {r | ∃ p γ, Feasible (gains h) p γ ∧ Sparse γ ∧ r=power p} := by
  refine ⟨hsg_witness h hp, ?_⟩
  have hpw : power (witnessPower h) = 73/(27*h^2) + 3/17 := by
    simp [power, witnessPower, Fin.sum_univ_two]
  rw [hpw]
  have hH : 0 < h ^ 2 := by positivity
  have hm : 73/(27*h^2) + 3/17 <
      min (min (481/(144*h^2)) (481/144)) (min (16/9) (16/(9*h^2)+9/16)) := by
    have k1 : 73/(27*h^2) + 3/17 < 481/(144*h^2) := by
      rw [div_add' _ _ _ (by positivity), div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have k2 : 73/(27*h^2) + 3/17 < 481/144 := by
      rw [div_add' _ _ _ (by positivity), div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have k3 : 73/(27*h^2) + 3/17 < 16/9 := by
      rw [div_add' _ _ _ (by positivity), div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have k4 : 73/(27*h^2) + 3/17 < 16/(9*h^2)+9/16 := by
      rw [div_add' _ _ _ (by positivity), div_add' _ _ _ (by positivity),
        div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    exact lt_min (lt_min k1 k2) (lt_min k3 k4)
  refine lt_of_lt_of_le hm (le_csInf ?_ ?_)
  · obtain ⟨hf, hs⟩ := hsg_nonempty h hp
    exact ⟨_, _, _, hf, hs, rfl⟩
  · rintro r ⟨p, γ, hf, hs, rfl⟩
    exact (hsg_lower h hp p γ hf hs).le
