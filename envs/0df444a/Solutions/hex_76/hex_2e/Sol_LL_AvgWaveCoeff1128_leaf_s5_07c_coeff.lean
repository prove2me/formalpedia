-- Prove2me | solution 1 for LL_AvgWaveCoeff1128.leaf_s5_07c_coeff
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-11-30T06:06:41.248336+00:00
-- url     : https://prove2.me/submissions/ec257d18-aef1-4478-bcb4-ed183aefaff8

import Mathlib
import Definitions.hex_17.hex_3d.Def_LL_AvgWaveCoeff1128_s5SqCoeff
import Definitions.hex_cb.hex_b7.Def_LL_AvgWaveCoeff1128_s5AvgWave
import Definitions.hex_aa.hex_4e.Def_LL_AvgWaveCoeff1128_eC

namespace AvgWaveWork
open LL_AvgWaveCoeff1128 MeasureTheory intervalIntegral

noncomputable def w (t : ℝ) : ℂ := (-1 : ℂ) ^ ⌊t⌋

lemma w_periodic : Function.Periodic w 2 := by
  intro t
  have : ⌊t + 2⌋ = ⌊t⌋ + 2 := by
    have := Int.floor_add_intCast t 2
    exact_mod_cast this
  simp only [w, this, zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)]
  norm_num

lemma norm_w (t : ℝ) : ‖w t‖ = 1 := by simp [w]

lemma w_meas : Measurable w :=
  (measurable_of_countable (fun n : ℤ => (-1 : ℂ) ^ n)).comp measurable_id.floor

lemma w_of_mem (n : ℤ) {t : ℝ} (h1 : (n : ℝ) ≤ t) (h2 : t < n + 1) : w t = (-1 : ℂ) ^ n := by
  simp [w, Int.floor_eq_iff.mpr ⟨h1, h2⟩]

lemma norm_eC (x : ℝ) : ‖eC x‖ = 1 := by
  rw [eC, Complex.norm_exp]; simp

lemma eC_cont : Continuous eC := by unfold eC; fun_prop

/-- bounded measurable functions are interval integrable -/
lemma ii_of_bound {f : ℝ → ℂ} (hf : Measurable f) (hb : ∀ x, ‖f x‖ ≤ 1) (a b : ℝ) :
    IntervalIntegrable f volume a b := by
  rw [intervalIntegrable_iff]
  have : IsFiniteMeasure (volume.restrict (Set.uIoc a b)) := by
    refine isFiniteMeasure_restrict.mpr ?_
    simp [Set.uIoc]
  exact Integrable.of_bound hf.aestronglyMeasurable 1 (Filter.Eventually.of_forall hb)


lemma congr_Ioo {f g : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b) (h : ∀ x ∈ Set.Ioo a b, f x = g x) :
    ∫ x in a..b, f x = ∫ x in a..b, g x := by
  rw [integral_of_le hab, integral_of_le hab, integral_Ioc_eq_integral_Ioo,
    integral_Ioc_eq_integral_Ioo]
  exact setIntegral_congr_fun measurableSet_Ioo h

lemma eC_add (x y : ℝ) : eC (x + y) = eC x * eC y := by
  simp only [eC, Complex.ofReal_add, ← Complex.exp_add]; ring_nf

lemma eC_int (n : ℤ) : eC n = 1 := by
  rw [eC, show (2 * Real.pi * Complex.I * ((n : ℝ) : ℂ)) = n * (2 * Real.pi * Complex.I) by
    push_cast; ring]
  exact Complex.exp_int_mul_two_pi_mul_I n

lemma eC_neg_half (h : ℤ) : eC (-((h : ℝ) / 2)) = (-1 : ℂ) ^ h := by
  rw [eC, show (2 * Real.pi * Complex.I * ((-((h : ℝ) / 2) : ℝ) : ℂ)) =
      h * (-(Real.pi * Complex.I)) by push_cast; ring, Complex.exp_int_mul, Complex.exp_neg,
      Complex.exp_pi_mul_I]
  norm_num

noncomputable def F (h : ℤ) (u : ℝ) : ℂ := eC (-((h : ℝ) / 2 * u)) * w u

lemma F_meas (h : ℤ) : Measurable (F h) :=
  ((eC_cont.comp (by fun_prop)).measurable).mul w_meas

lemma norm_F (h : ℤ) (u : ℝ) : ‖F h u‖ ≤ 1 := by
  simp [F, norm_eC, norm_w]

lemma K_eq (h : ℤ) :
    ∫ u in (0:ℝ)..2, F h u = (1 - (-1 : ℂ) ^ h) * ∫ u in (0:ℝ)..1, eC (-((h : ℝ) / 2 * u)) := by
  rw [← integral_add_adjacent_intervals (b := 1) (ii_of_bound (F_meas h) (norm_F h) _ _)
    (ii_of_bound (F_meas h) (norm_F h) _ _)]
  have h1 : ∫ u in (0:ℝ)..1, F h u = ∫ u in (0:ℝ)..1, eC (-((h : ℝ) / 2 * u)) := by
    refine congr_Ioo zero_le_one fun x hx => ?_
    rw [F, w_of_mem 0 (by simpa using hx.1.le) (by simpa using hx.2)]; simp
  have h2 : ∫ u in (1:ℝ)..2, F h u
      = -(-1 : ℂ) ^ h * ∫ u in (0:ℝ)..1, eC (-((h : ℝ) / 2 * u)) := by
    have := integral_comp_add_right (a := (0:ℝ)) (b := 1) (F h) 1
    rw [zero_add, show (1:ℝ) + 1 = 2 by norm_num] at this
    rw [← this, ← intervalIntegral.integral_const_mul]
    refine congr_Ioo zero_le_one fun x hx => ?_
    rw [F, w_of_mem 1 (by push_cast; linarith [hx.1]) (by push_cast; linarith [hx.2]),
      show -((h : ℝ) / 2 * (x + 1)) = -((h : ℝ) / 2) + -((h : ℝ) / 2 * x) by ring, eC_add,
      eC_neg_half]
    ring
  rw [h1, h2]; ring


lemma eC_lin (a u : ℝ) : eC (a * u) = Complex.exp ((2 * Real.pi * Complex.I * a) * u) := by
  rw [eC]; push_cast; ring_nf

lemma int_eC_lin (a : ℝ) (ha : a ≠ 0) (p q : ℝ) :
    ∫ u in p..q, eC (a * u) = (eC (a * q) - eC (a * p)) / (2 * Real.pi * Complex.I * a) := by
  have hc : (2 * Real.pi * Complex.I * a : ℂ) ≠ 0 := by
    have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have : (a : ℂ) ≠ 0 := by exact_mod_cast ha
    simp_all [Complex.I_ne_zero]
  simp only [eC_lin]
  exact integral_exp_mul_complex hc

lemma F_periodic (h : ℤ) : Function.Periodic (F h) 2 := by
  intro u
  rw [F, F, w_periodic, show -((h : ℝ) / 2 * (u + 2)) = -((h : ℝ) / 2 * u) + ((-h : ℤ) : ℝ) by
    push_cast; ring, eC_add, eC_int, mul_one]

lemma G_eq (h : ℤ) (s : ℝ) :
    ∫ y in (0:ℝ)..2, eC (-((h : ℝ) / 2 * y)) * w (y + s)
      = eC ((h : ℝ) / 2 * s) * ∫ u in (0:ℝ)..2, F h u := by
  have e : ∀ y : ℝ, eC (-((h : ℝ) / 2 * y)) * w (y + s) = eC ((h : ℝ) / 2 * s) * F h (y + s) := by
    intro y
    rw [F, show -((h : ℝ) / 2 * y) = (h : ℝ) / 2 * s + -((h : ℝ) / 2 * (y + s)) by ring, eC_add]
    ring
  simp_rw [e]
  rw [intervalIntegral.integral_const_mul, integral_comp_add_right, zero_add, add_comm (2:ℝ) s]
  have := (F_periodic h).intervalIntegral_add_eq s 0
  rw [zero_add] at this
  rw [this]

lemma swap_ii {g : ℝ → ℝ → ℂ} (hg : Measurable (Function.uncurry g))
    (hb : ∀ y s, ‖g y s‖ ≤ 1) {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) :
    ∫ y in a..b, ∫ s in c..d, g y s = ∫ s in c..d, ∫ y in a..b, g y s := by
  simp only [integral_of_le hab, integral_of_le hcd]
  have : IsFiniteMeasure (volume.restrict (Set.Ioc a b)) :=
    isFiniteMeasure_restrict.mpr (by simp)
  have : IsFiniteMeasure (volume.restrict (Set.Ioc c d)) :=
    isFiniteMeasure_restrict.mpr (by simp)
  exact integral_integral_swap (Integrable.of_bound hg.aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun p => hb p.1 p.2))


lemma eC_sub_neg (x : ℝ) :
    eC x - eC (-x) = 2 * Complex.I * ((Real.sin (2 * Real.pi * x) : ℝ) : ℂ) := by
  rw [Complex.ofReal_sin, Complex.sin, eC, eC]
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring_nf

lemma avg_rw (Δ y : ℝ) :
    s5AvgWave Δ y = ((1 / (2 * Δ) : ℝ) : ℂ) * ∫ s in (-Δ)..Δ, w (y + s) := by
  rw [s5AvgWave, integral_comp_add_left, ← sub_eq_add_neg]
  rfl

theorem main (Δ : ℝ) (hΔ₀ : 0 < Δ) (h : ℤ) :
    (1 / 2 : ℂ) * ∫ y in (0 : ℝ)..2, eC (-(h / 2 * y)) * s5AvgWave Δ y = s5SqCoeff Δ h := by
  have hmeas : Measurable (Function.uncurry fun y s : ℝ => eC (-((h : ℝ) / 2 * y)) * w (y + s)) :=
    ((eC_cont.comp (by fun_prop)).measurable).mul (w_meas.comp (by fun_prop))
  have hbd : ∀ y s : ℝ, ‖eC (-((h : ℝ) / 2 * y)) * w (y + s)‖ ≤ 1 := by
    intro y s; simp [norm_eC, norm_w]
  have step : ∫ y in (0 : ℝ)..2, eC (-(h / 2 * y)) * s5AvgWave Δ y
      = ((1 / (2 * Δ) : ℝ) : ℂ) * ((∫ s in (-Δ)..Δ, eC ((h : ℝ) / 2 * s)) *
          ∫ u in (0:ℝ)..2, F h u) := by
    have e1 : ∀ y : ℝ, eC (-((h : ℝ) / 2 * y)) * s5AvgWave Δ y
        = ((1 / (2 * Δ) : ℝ) : ℂ) * ∫ s in (-Δ)..Δ, eC (-((h : ℝ) / 2 * y)) * w (y + s) := by
      intro y; rw [avg_rw, intervalIntegral.integral_const_mul]; ring
    simp_rw [e1]
    rw [intervalIntegral.integral_const_mul,
      swap_ii hmeas hbd (by norm_num) (by linarith : -Δ ≤ Δ)]
    simp_rw [G_eq]
    rw [intervalIntegral.integral_mul_const]
  rw [step, K_eq]
  rcases Int.even_or_odd h with he | ho
  · rw [Even.neg_one_zpow he, s5SqCoeff, if_neg (Int.not_odd_iff_even.mpr he)]; ring
  have hh : (h : ℝ) ≠ 0 := by
    have : h ≠ 0 := by rintro rfl; simp at ho
    exact_mod_cast this
  have hJ : ∫ u in (0:ℝ)..1, eC (-((h : ℝ) / 2 * u)) = 2 / (Real.pi * Complex.I * h) := by
    simp_rw [← neg_mul]
    rw [int_eC_lin _ (by simpa using hh), mul_one, mul_zero, eC_neg_half, Odd.neg_one_zpow ho]
    simp only [show eC 0 = 1 by simp [eC]]
    have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have : (h : ℂ) ≠ 0 := by exact_mod_cast hh
    push_cast
    field_simp
    ring_nf
  have hI : ∫ s in (-Δ)..Δ, eC ((h : ℝ) / 2 * s)
      = 2 * ((Real.sin (Real.pi * h * Δ) : ℝ) : ℂ) / (Real.pi * h) := by
    rw [int_eC_lin _ (by simpa using hh), show (h : ℝ) / 2 * -Δ = -((h : ℝ) / 2 * Δ) by ring,
      eC_sub_neg, show 2 * Real.pi * ((h : ℝ) / 2 * Δ) = Real.pi * h * Δ by ring]
    have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have : (h : ℂ) ≠ 0 := by exact_mod_cast hh
    push_cast
    field_simp
  rw [Odd.neg_one_zpow ho, hJ, hI, s5SqCoeff, if_pos ho]
  have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have : (h : ℂ) ≠ 0 := by exact_mod_cast hh
  have : (Δ : ℂ) ≠ 0 := by exact_mod_cast hΔ₀.ne'
  push_cast
  field_simp
  ring_nf
  simp [Complex.I_sq]

end AvgWaveWork

open LL_AvgWaveCoeff1128 in
theorem solution (Δ : ℝ) (hΔ₀ : 0 < Δ) (_hΔ₁ : Δ ≤ 1 / 4) (h : ℤ) :
    (1 / 2 : ℂ) * ∫ y in (0 : ℝ)..2, eC (-(h / 2 * y)) * s5AvgWave Δ y = s5SqCoeff Δ h :=
  AvgWaveWork.main Δ hΔ₀ h
