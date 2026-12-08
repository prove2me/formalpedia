-- Prove2me | solution 1 for Helfgott.etaU_coeff_summable_book
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-08T16:36:30.618439+00:00
-- url     : https://prove2.me/submissions/9b202e08-59e5-4fab-b63d-d96771568736

import Mathlib
import Definitions.hex_d5.hex_b1.Def_Helfgott_etaU

open MeasureTheory
open ArithmeticFunction (vonMangoldt_nonneg vonMangoldt_le_log)
open scoped BigOperators Classical ArithmeticFunction.vonMangoldt

namespace Helfgott

/-! ## Summability from Gaussian decay -/

/-- `e^{-ct²} ≤ e^{1/(4c)} e^{-t}`. -/
theorem exp_neg_sq_le (c t : ℝ) (hc : 0 < c) :
    Real.exp (-c * t ^ 2) ≤ Real.exp (1 / (4 * c)) * Real.exp (-t) := by
  rw [← Real.exp_add, Real.exp_le_exp]
  have : 0 ≤ c * (t - 1 / (2 * c)) ^ 2 := by positivity
  have e : c * (t - 1 / (2 * c)) ^ 2 = c * t ^ 2 - t + 1 / (4 * c) := by
    field_simp; ring
  linarith

/-- If `|η(t)| ≤ C tᵏ e^{-ct²}` for `t ≥ 0`, then `∑ₙ Λ(n) |η(n/x)|` converges for `x > 0`. -/
theorem summable_vonMangoldt_mul {η : ℝ → ℝ} {x C c : ℝ} {k : ℕ} (hx : 0 < x) (hc : 0 < c)
    (hη : ∀ t, 0 ≤ t → |η t| ≤ C * t ^ k * Real.exp (-c * t ^ 2)) :
    Summable fun n : ℕ => ‖((Λ n * η (n / x) : ℝ) : ℂ)‖ := by
  have hs := (Real.summable_pow_mul_exp_neg_nat_mul (k + 1) (inv_pos.2 hx)).mul_left
    (|C| * (x⁻¹) ^ k * Real.exp (1 / (4 * c)))
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hs
  rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg vonMangoldt_nonneg]
  have ht : (0:ℝ) ≤ n / x := by positivity
  have hΛ : Λ n ≤ n := vonMangoldt_le_log.trans (Real.log_le_self (Nat.cast_nonneg n))
  calc Λ n * |η (n / x)| ≤ n * (|C| * (n / x) ^ k * (Real.exp (1 / (4 * c)) * Real.exp (-(n / x)))) := by
        refine mul_le_mul hΛ ((hη _ ht).trans ?_) (abs_nonneg _) (Nat.cast_nonneg n)
        refine mul_le_mul (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
          (exp_neg_sq_le c _ hc) (Real.exp_pos _).le (by positivity)
    _ = _ := by
        rw [div_eq_mul_inv, mul_pow, neg_mul, mul_comm (x⁻¹) (n : ℝ)]
        ring

/-! ## `η_*` -/

theorem eta2_nonneg (r : ℝ) : 0 ≤ etaTwo r := by
  unfold etaTwo; split_ifs <;> positivity

theorem eta2_le (r : ℝ) : etaTwo r ≤ 3 := by
  unfold etaTwo
  have := Real.log_two_lt_d9
  split_ifs
  · have : max (Real.log 2 - |Real.log (2 * r)|) 0 ≤ Real.log 2 :=
      max_le (by linarith [abs_nonneg (Real.log (2 * r))]) (Real.log_nonneg (by norm_num))
    linarith
  · norm_num

theorem eta2_eq_zero {r : ℝ} (h : r ∉ Set.Ioo (1/4 : ℝ) 1) : etaTwo r = 0 := by
  unfold etaTwo
  split_ifs with hr
  · simp only [Set.mem_Ioo, not_and_or, not_lt] at h
    rw [max_eq_right, mul_zero]
    rw [sub_nonpos]
    rcases h with h | h
    · rw [abs_of_nonpos (Real.log_nonpos (by positivity) (by linarith))]
      have : Real.log (2 * r) ≤ Real.log (1/2) := Real.log_le_log (by positivity) (by linarith)
      rw [one_div, Real.log_inv] at this
      linarith
    · rw [abs_of_nonneg (Real.log_nonneg (by linarith))]
      exact Real.log_le_log (by norm_num) (by linarith)
  · rfl

theorem phi_le {u s : ℝ} (hu : 0 ≤ u) (h1 : u ≤ s) (h2 : s ≤ 4 * u) :
    phi s ≤ 16 * u ^ 2 * Real.exp (-u ^ 2 / 2) := by
  unfold phi
  have hs : 0 ≤ s := hu.trans h1
  apply mul_le_mul _ _ (Real.exp_pos _).le (by positivity)
  · nlinarith
  · rw [Real.exp_le_exp]
    have : u ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ hu h1 2
    linarith

/-- Gaussian bound for the book's `etaU` integral `∫ η₂(u/w) φ(w) dw/w`. -/
theorem abs_etaU_le {u : ℝ} (hu : 0 ≤ u) :
    |etaU u| ≤ 144 * u ^ 2 * Real.exp (-(u ^ 2) / 2) := by
  have hEq : etaU u = ∫ w in Set.Ioi (0:ℝ), etaTwo (u / w) * phi w / w := rfl
  rw [hEq]
  set g := (Set.Ioo u (4 * u)).indicator
    (fun _ => 12 * u * Real.exp (-(u ^ 2) / 2))
  have hgint : Integrable g := by
    refine (integrable_indicator_iff measurableSet_Ioo).2 ?_
    exact integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
  have hbound : ∀ r, ‖etaTwo (u / r) * phi r / r‖ ≤ g r := by
    intro r
    by_cases hr : r ∈ Set.Ioo u (4 * u)
    · simp only [g, Set.indicator_of_mem hr]
      obtain ⟨h1, h2⟩ := hr
      have hr0 : 0 < r := by linarith
      have hphi0 : 0 ≤ phi r := by unfold phi; positivity
      have heta0 : 0 ≤ etaTwo (u / r) := eta2_nonneg _
      have heta3 : etaTwo (u / r) ≤ 3 := eta2_le _
      rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_nonneg heta0,
        abs_of_nonneg hphi0, abs_of_pos hr0, div_le_iff₀ hr0]
      calc etaTwo (u / r) * phi r
          ≤ 3 * (r ^ 2 * Real.exp (-(r ^ 2) / 2)) := by
            rw [phi]
            exact mul_le_mul heta3 (le_refl _) hphi0 (by norm_num)
        _ ≤ 3 * (r ^ 2 * Real.exp (-(u ^ 2) / 2)) := by
            have hsq : u ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ hu h1.le 2
            have hexp : Real.exp (-(r ^ 2) / 2) ≤ Real.exp (-(u ^ 2) / 2) := by
              rw [Real.exp_le_exp]; nlinarith
            have := mul_le_mul_of_nonneg_left hexp (sq_nonneg r)
            nlinarith [this]
        _ ≤ 3 * ((4 * u) * r * Real.exp (-(u ^ 2) / 2)) := by
            have hr2 : r ^ 2 ≤ (4 * u) * r := by nlinarith [h2.le, hr0.le, sq_nonneg r]
            have := mul_le_mul_of_nonneg_right hr2 (Real.exp_pos (-(u ^ 2) / 2)).le
            nlinarith [this]
        _ = (12 * u * Real.exp (-(u ^ 2) / 2)) * r := by ring
    · have hzero : etaTwo (u / r) = 0 := by
        apply eta2_eq_zero
        intro hin
        obtain ⟨hlo, hhi⟩ := hin
        have hrpos : 0 < r := by
          by_contra h
          push Not at h
          have hnonpos : u / r ≤ 0 := by
            rcases lt_or_eq_of_le h with h' | h'
            · exact div_nonpos_of_nonneg_of_nonpos hu h'.le
            · subst h'; simp
          linarith
        have h1 : u < r := by
          have := (div_lt_iff₀ hrpos).1 hhi
          simpa using this
        have h2 : r < 4 * u := by
          have := (lt_div_iff₀ hrpos).1 hlo
          nlinarith
        exact hr (Set.mem_Ioo.2 ⟨h1, h2⟩)
      rw [hzero, zero_mul, zero_div, norm_zero]
      exact Set.indicator_nonneg
        (fun _ _ => mul_nonneg (mul_nonneg (by norm_num) hu) (Real.exp_pos _).le) r
  have := norm_integral_le_of_norm_le (μ := volume.restrict (Set.Ioi 0)) hgint.integrableOn
    (Filter.Eventually.of_forall hbound)
  rw [Real.norm_eq_abs] at this
  refine (this.trans (setIntegral_le_integral hgint
    (Filter.Eventually.of_forall fun r => Set.indicator_nonneg
      (fun _ _ => mul_nonneg (mul_nonneg (by norm_num) hu) (Real.exp_pos _).le) r))).trans ?_
  rw [integral_indicator measurableSet_Ioo, setIntegral_const,
    Real.volume_real_Ioo_of_le (by linarith), smul_eq_mul]
  nlinarith [show (0:ℝ) ≤ u ^ 2 * Real.exp (-(u ^ 2) / 2) by positivity]

theorem etaU_coeff_summable_aux {y : ℝ} (hy : 0 < y) :
    Summable fun n : ℕ => ‖((Λ n * etaU (n / y) : ℝ) : ℂ)‖ :=
  summable_vonMangoldt_mul (η := etaU) (c := 1/2) (C := 144) (k := 2) hy
    (by norm_num : (0:ℝ) < 1/2)
    (fun t ht => by
      have h := abs_etaU_le ht
      have e : -(1/2 : ℝ) * t ^ 2 = -(t ^ 2) / 2 := by ring
      rw [e]
      exact h)

end Helfgott

open Helfgott in
/-- **Summability of the `Λ(n)·η(n/y)` coefficients.** -/
theorem solution {y : ℝ} (hy : 0 < y) :
    Summable fun n : ℕ => ‖((ArithmeticFunction.vonMangoldt n * etaU (n / y) : ℝ) : ℂ)‖ :=
  etaU_coeff_summable_aux hy
