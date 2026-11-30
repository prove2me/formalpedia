-- Prove2me | solution 1 for GrossWilsonK3.lemma_3_1_c
-- status  : ACCEPTED   (prove)
-- author  : @sideart314
-- created : 2026-11-30T05:48:28.14828+00:00
-- url     : https://prove2.me/submissions/25b0d2c9-b75e-4d4f-9022-d31a6955a8eb

import Mathlib
import Definitions.hex_01.hex_54.Def_GrossWilsonK3_OoguriVafa
import Theorems.hex_b4.hex_58.Thm_GrossWilsonK3_lemma_3_1_b

open Filter Real MeasureTheory Set

namespace GrossWilsonK3.L31c

lemma self_le_cosh {t : ℝ} (ht : 0 ≤ t) : t ≤ Real.cosh t :=
  (Real.self_le_sinh_iff.2 ht).trans (Real.sinh_lt_cosh t).le

lemma integrableOn_K0 {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun t => Real.exp (-x * Real.cosh t)) (Ioi 0) := by
  refine (exp_neg_integrableOn_Ioi 0 hx).mono' (by fun_prop) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t (ht : 0 < t) => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
  nlinarith [self_le_cosh ht.le]

lemma besselK0_le {x0 x : ℝ} (h0 : 0 < x0) (h : x0 ≤ x) :
    besselK0 x ≤ Real.exp (-(x - x0)) * besselK0 x0 := by
  unfold besselK0
  rw [← integral_const_mul]
  refine setIntegral_mono_on (integrableOn_K0 (by linarith))
    ((integrableOn_K0 h0).const_mul _) measurableSet_Ioi fun t _ => ?_
  rw [← Real.exp_add, Real.exp_le_exp]
  nlinarith [mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 (Real.one_le_cosh t))]

lemma besselK0_nonneg (x : ℝ) : 0 ≤ besselK0 x :=
  integral_nonneg fun _ => (Real.exp_pos _).le

lemma summable_exp_abs {α : ℝ} (hα : 0 < α) (C : ℝ) :
    Summable (fun m : ℤ => C * Real.exp (-(α * |(m : ℝ)|))) := by
  apply Summable.mul_left
  have hg : Summable (fun n : ℕ => Real.exp (-α) ^ n) :=
    summable_geometric_of_lt_one (Real.exp_pos _).le
      (by simpa using Real.exp_lt_exp.2 (show -α < 0 by linarith))
  apply Summable.of_nat_of_neg
  · refine hg.congr fun n => ?_
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    rw [abs_of_nonneg (Nat.cast_nonneg n)]
    ring
  · refine hg.congr fun n => ?_
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    rw [abs_neg, abs_of_nonneg (Nat.cast_nonneg n)]
    ring


lemma norm_cexp_phase {ε : ℝ} (u : ℝ) (m : ℤ) :
    ‖Complex.exp (2 * π * Complex.I * m * u / ε)‖ = 1 := by
  have : (2 * π * Complex.I * m * u / ε : ℂ) = ((2 * π * m * u / ε : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [this, Complex.norm_exp_ofReal_mul_I]

/-- For `x ≥ 1` and `m ≠ 0`: `K₀(x|m|) ≤ K₀(1) e² e^{-|m|} e^{-x}`. -/
lemma K0_tail {x : ℝ} (hx : 1 ≤ x) {m : ℤ} (hm : m ≠ 0) :
    besselK0 (x * |(m : ℝ)|) ≤
      besselK0 1 * (Real.exp 2 * Real.exp (-(1 * |(m : ℝ)|))) * Real.exp (-x) := by
  have hm1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm
  have h := besselK0_le one_pos (by nlinarith : (1 : ℝ) ≤ x * |(m : ℝ)|)
  have he : Real.exp (-(x * |(m : ℝ)| - 1)) ≤
      Real.exp 2 * Real.exp (-(1 * |(m : ℝ)|)) * Real.exp (-x) := by
    rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    nlinarith [mul_nonneg (sub_nonneg.2 hx) (sub_nonneg.2 hm1)]
  calc besselK0 (x * |(m : ℝ)|) ≤ Real.exp (-(x * |(m : ℝ)| - 1)) * besselK0 1 := h
    _ ≤ (Real.exp 2 * Real.exp (-(1 * |(m : ℝ)|)) * Real.exp (-x)) * besselK0 1 :=
        mul_le_mul_of_nonneg_right he (besselK0_nonneg 1)
    _ = _ := by ring

end GrossWilsonK3.L31c

open GrossWilsonK3 GrossWilsonK3.L31c in
/-- Gross–Wilson, Lemma 3.1(c). -/
theorem solution :
    ∃ C : ℝ, ∀ r₀ : ℝ, 0 < r₀ → r₀ < 1 → ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ∀ p ∈ ovDomain ε, r₀ < yNorm p →
        |ovV0 ε p + 1 / (4 * π * ε) * Real.log (yNorm p ^ 2)| ≤
          C / ε * Real.exp (-2 * π * yNorm p / ε) := by
  refine ⟨besselK0 1 * (∑' m : ℤ, Real.exp 2 * Real.exp (-(1 * |(m : ℝ)|))) / (2 * π),
    fun r₀ hr₀ _ => ⟨2 * π * r₀, by positivity, fun ε hε hεlt p hp hr => ?_⟩⟩
  have hρ : 0 < yNorm p := hr₀.trans hr
  have hx : 1 ≤ 2 * π * yNorm p / ε := by
    rw [le_div_iff₀ hε]
    nlinarith [Real.pi_pos]
  have hb := lemma_3_1_b ε hε p hp hρ.ne'
  set f : ℤ → ℂ := fun m => if m = 0 then 0 else
    ((1 / (2 * π * ε) : ℝ) : ℂ) * Complex.exp (2 * π * Complex.I * m * p 0 / ε) *
      ((besselK0 (2 * π * |(m : ℝ)| * yNorm p / ε) : ℝ) : ℂ) with hf
  have hS : ((ovV0 ε p + 1 / (4 * π * ε) * Real.log (yNorm p ^ 2) : ℝ) : ℂ) = ∑' m, f m := by
    rw [Complex.ofReal_add, hb]
    push_cast
    ring
  set B : ℝ := 1 / (2 * π * ε) * besselK0 1 * Real.exp (-(2 * π * yNorm p / ε)) with hB
  have hfn : ∀ m, ‖f m‖ ≤ B * (Real.exp 2 * Real.exp (-(1 * |(m : ℝ)|))) := by
    intro m
    by_cases hm : m = 0
    · simp only [hf, hm, if_true, norm_zero]
      have := besselK0_nonneg 1
      positivity
    · simp only [hf, hm, if_false]
      rw [norm_mul, norm_mul, norm_cexp_phase, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by positivity),
        abs_of_nonneg (besselK0_nonneg _), mul_one]
      have hxm : 2 * π * |(m : ℝ)| * yNorm p / ε = (2 * π * yNorm p / ε) * |(m : ℝ)| := by ring
      rw [hxm]
      calc 1 / (2 * π * ε) * besselK0 ((2 * π * yNorm p / ε) * |(m : ℝ)|)
          ≤ 1 / (2 * π * ε) * (besselK0 1 * (Real.exp 2 * Real.exp (-(1 * |(m : ℝ)|))) *
              Real.exp (-(2 * π * yNorm p / ε))) :=
            mul_le_mul_of_nonneg_left (K0_tail hx hm) (by positivity)
        _ = B * (Real.exp 2 * Real.exp (-(1 * |(m : ℝ)|))) := by rw [hB]; ring
  have hsum : Summable (fun m : ℤ => B * (Real.exp 2 * Real.exp (-(1 * |(m : ℝ)|)))) :=
    (summable_exp_abs one_pos (Real.exp 2)).mul_left B
  have hnorm : Summable (fun m => ‖f m‖) :=
    Summable.of_nonneg_of_le (fun m => norm_nonneg _) hfn hsum
  calc |ovV0 ε p + 1 / (4 * π * ε) * Real.log (yNorm p ^ 2)| = ‖∑' m, f m‖ := by
        rw [← hS, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ ∑' m, ‖f m‖ := norm_tsum_le_tsum_norm hnorm
    _ ≤ ∑' m : ℤ, B * (Real.exp 2 * Real.exp (-(1 * |(m : ℝ)|))) :=
        Summable.tsum_le_tsum hfn hnorm hsum
    _ = B * ∑' m : ℤ, Real.exp 2 * Real.exp (-(1 * |(m : ℝ)|)) := tsum_mul_left
    _ = _ := by
        rw [hB, show -2 * π * yNorm p / ε = -(2 * π * yNorm p / ε) by ring]
        field_simp
