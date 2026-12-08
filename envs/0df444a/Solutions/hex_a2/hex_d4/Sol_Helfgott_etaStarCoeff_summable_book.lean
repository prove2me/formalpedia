-- Prove2me | solution 1 for Helfgott.etaStarCoeff_summable_book
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-08T03:30:46.08848+00:00
-- url     : https://prove2.me/submissions/7efcfd81-a407-468b-8cba-f6f1e850fa74

import Mathlib
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Definitions.hex_c9.hex_3e.Def_Helfgott_Smoothings
import Definitions.hex_21.hex_eb.Def_Helfgott_BookConstants
open MeasureTheory Set Finset
open scoped BigOperators Topology
open Helfgott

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
    Summable fun n : ℕ => ‖(((ArithmeticFunction.vonMangoldt n : ℝ) * η (n / x) : ℝ) : ℂ)‖ := by
  have hs := (Real.summable_pow_mul_exp_neg_nat_mul (k + 1) (inv_pos.2 hx)).mul_left
    (|C| * (x⁻¹) ^ k * Real.exp (1 / (4 * c)))
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hs
  rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
  have ht : (0:ℝ) ≤ n / x := by positivity
  have hΛ : (ArithmeticFunction.vonMangoldt n : ℝ) ≤ n := ArithmeticFunction.vonMangoldt_le_log.trans (Real.log_le_self (Nat.cast_nonneg n))
  calc (ArithmeticFunction.vonMangoldt n : ℝ) * |η (n / x)| ≤ n * (|C| * (n / x) ^ k * (Real.exp (1 / (4 * c)) * Real.exp (-(n / x)))) := by
        refine mul_le_mul hΛ ((hη _ ht).trans ?_) (abs_nonneg _) (Nat.cast_nonneg n)
        refine mul_le_mul (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
          (exp_neg_sq_le c _ hc) (Real.exp_pos _).le (by positivity)
    _ = _ := by
        rw [div_eq_mul_inv, mul_pow, neg_mul, mul_comm (x⁻¹) (n : ℝ)]
        ring

/-! ## `η_*` -/


theorem etaTwo_nonneg (r : ℝ) : 0 ≤ etaTwo r := by
  unfold etaTwo; split_ifs <;> positivity

theorem etaTwo_le (r : ℝ) : etaTwo r ≤ 3 := by
  unfold etaTwo
  have := Real.log_two_lt_d9
  split_ifs
  · have : max (Real.log 2 - |Real.log (2 * r)|) 0 ≤ Real.log 2 :=
      max_le (by linarith [abs_nonneg (Real.log (2 * r))]) (Real.log_nonneg (by norm_num))
    linarith
  · norm_num

theorem etaTwo_eq_zero {r : ℝ} (h : r ∉ Set.Ioo (1/4 : ℝ) 1) : etaTwo r = 0 := by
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



theorem phi_nonneg_per (w : ℝ) : 0 ≤ phi w := by
  unfold phi; positivity

theorem abs_etaStar_le_book {t : ℝ} (ht : 0 ≤ t) :
    |etaStar t| ≤ 36 * κ ^ 2 * t ^ 2 * Real.exp (-(κ ^ 2 / 2) * t ^ 2) := by
  have hκ : (0 : ℝ) < κ := by rw [κ]; norm_num
  set a : ℝ := κ * t with ha
  have ha0 : 0 ≤ a := by positivity
  set K : ℝ := 12 * a * Real.exp (-(a ^ 2) / 2) with hK
  have hK0 : 0 ≤ K := by positivity
  set g : ℝ → ℝ := (Set.Ioo a (4 * a)).indicator fun _ => K with hgdef
  have hgint : Integrable g := by
    refine (integrable_indicator_iff measurableSet_Ioo).2 ?_
    exact integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
  have hoff : ∀ r : ℝ, 0 < r → r ∉ Set.Ioo a (4 * a) → etaTwo (κ * t / r) = 0 := by
    intro r hr0 hin
    rcases lt_trichotomy r a with hlt | heq | hgt
    · -- r < a
      by_cases haz : a = 0
      · have hkt : κ * t = 0 := by rw [← ha]; exact haz
        rw [hkt]; norm_num [etaTwo]
      · have hge : 1 ≤ κ * t / r := by
          rw [le_div_iff₀ hr0]
          have h1 : r ≤ κ * t := by rw [← ha]; exact le_of_lt hlt
          simpa using h1
        refine etaTwo_eq_zero fun hmem => ?_
        exact absurd hmem.2 (not_lt.2 hge)
    · -- r = a
      subst heq
      by_cases haz : a = 0
      · have hkt : κ * t = 0 := by rw [← ha]; exact haz
        rw [hkt]; norm_num [etaTwo]
      · have h1 : κ * t / a = 1 := by rw [← ha]; exact div_self haz
        rw [h1]
        refine etaTwo_eq_zero ?_
        simp
    · -- a < r
      have h4 : 4 * a ≤ r := by
        by_contra hcon
        push Not at hcon
        exact hin ⟨by linarith, hcon⟩
      have hle' : κ * t / r ≤ 1 / 4 := by
        rw [div_le_iff₀ hr0]
        have h1 : κ * t ≤ (1 / 4) * r := by rw [← ha]; linarith
        simpa using h1
      refine etaTwo_eq_zero fun hmem => ?_
      exact absurd hmem.1 (not_lt.2 hle')
  have hbound : ∀ r ∈ Set.Ioi (0 : ℝ), ‖etaTwo (κ * t / r) * phi r / r‖ ≤ g r := by
    intro r hr
    have hr0 : 0 < r := hr
    by_cases hin : r ∈ Set.Ioo a (4 * a)
    · rw [hgdef]
      rw [Set.indicator_apply, if_pos hin]
      rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_nonneg (etaTwo_nonneg _),
        abs_of_nonneg (phi_nonneg_per r), abs_of_pos hr0]
      have har : 0 < a := by nlinarith [hin.2, hr0]
      have hphi : phi r / r ≤ 4 * a * Real.exp (-(a ^ 2) / 2) := by
        have h1 : phi r / r = r * Real.exp (-(r ^ 2) / 2) := by
          unfold phi; field_simp
        rw [h1]
        have h2 : Real.exp (-(r ^ 2) / 2) ≤ Real.exp (-(a ^ 2) / 2) := by
          rw [Real.exp_le_exp]
          have : a ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (le_of_lt har) (le_of_lt hin.1) 2
          linarith
        exact mul_le_mul (le_of_lt hin.2) h2 (Real.exp_pos _).le (by positivity)
      have hb1 : etaTwo (κ * t / r) * (phi r / r) ≤ 3 * (phi r / r) :=
        mul_le_mul_of_nonneg_right (etaTwo_le _) (div_nonneg (phi_nonneg_per r) (le_of_lt hr0))
      calc etaTwo (κ * t / r) * phi r / r
          = etaTwo (κ * t / r) * (phi r / r) := by ring
        _ ≤ 3 * (phi r / r) := hb1
        _ ≤ 3 * (4 * a * Real.exp (-(a ^ 2) / 2)) :=
            mul_le_mul_of_nonneg_left hphi (by norm_num)
        _ = K := by rw [hK]; ring
    · rw [hgdef]
      rw [Set.indicator_apply, if_neg hin, hoff r hr0 hin]
      simp
  have hmain := norm_integral_le_of_norm_le (μ := volume.restrict (Set.Ioi 0))
    hgint.integrableOn ((ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall hbound))
  rw [Real.norm_eq_abs] at hmain
  have hsub : Set.Ioo a (4 * a) ⊆ Set.Ioi (0 : ℝ) := by
    intro x hx
    show 0 < x
    nlinarith [hx.1, hx.2, ha0]
  have hreal : (volume.restrict (Set.Ioi (0 : ℝ))).real (Set.Ioo a (4 * a)) = 3 * a := by
    rw [Measure.real_def, Measure.restrict_apply measurableSet_Ioo,
      Set.inter_eq_left.2 hsub, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith)]
    ring
  have hval : ∫ r in Set.Ioi (0 : ℝ), g r = K * (3 * a) := by
    rw [hgdef, integral_indicator measurableSet_Ioo, setIntegral_const, hreal, smul_eq_mul]
    ring
  unfold etaStar mellinConv
  refine hmain.trans ?_
  rw [hval, hK]
  have hfin : 12 * a * Real.exp (-(a ^ 2) / 2) * (3 * a)
      = 36 * κ ^ 2 * t ^ 2 * Real.exp (-(κ ^ 2 / 2) * t ^ 2) := by
    rw [ha]; ring
  rw [hfin]

theorem summable_etaStar_real {x : ℝ} (hx : 0 < x) :
    Summable fun n : ℕ => ‖(((ArithmeticFunction.vonMangoldt n : ℝ) * etaStar (n / x) : ℝ) : ℂ)‖ :=
  summable_vonMangoldt_mul (η := etaStar) (C := 36 * κ ^ 2) (c := κ ^ 2 / 2) (k := 2) hx
    (by rw [κ]; norm_num) fun _ ht => abs_etaStar_le_book ht

theorem solution {x : ℝ} (hx : 0 < x) :
    Summable (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℝ) * ‖etaStar ((n : ℝ) / x)‖) := by
  have h := summable_etaStar_real hx
  refine h.congr (fun n => ?_)
  rw [Complex.norm_real, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg, Real.norm_eq_abs]
