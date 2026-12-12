-- Prove2me | solution 1 for VSPSqrt.lemma_5_1
-- status  : ACCEPTED   (prove)
-- author  : @Chengu Wang
-- created : 2026-12-12T20:26:01.41461+00:00
-- url     : https://prove2.me/submissions/d5230700-8d2f-4fc4-9857-31a967db2389

import Mathlib
import Definitions.hex_22.hex_7c.Def_VSPSqrt_Gaussian

open MeasureTheory ProbabilityTheory Complex Set
open scoped ENNReal

namespace VSPSqrt.Lemma51Aux

/-- `Γ(p+1) ≤ p^p` for `p ≥ 1`. -/
lemma Gamma_add_one_le_rpow_self : ∀ (N : ℕ) (p : ℝ), 1 ≤ p → p ≤ N + 2 →
    Real.Gamma (p + 1) ≤ p ^ p := by
  intro N
  induction N with
  | zero =>
    intro p hp1 hp2
    simp only [Nat.cast_zero, zero_add] at hp2
    have hself : p ≤ p ^ p := by
      simpa using Real.rpow_le_rpow_of_exponent_le hp1 hp1
    rcases hp1.eq_or_lt with h1 | h1
    · subst h1; norm_num
    rcases hp2.eq_or_lt with h2 | h2
    · subst h2
      have : Real.Gamma ((2 : ℝ) + 1) = 2 := by
        rw [show (2 : ℝ) + 1 = ((2 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
        norm_num
      rw [this]; norm_num
    have hkey := Real.Gamma_mul_add_mul_le_rpow_Gamma_mul_rpow_Gamma (s := 2) (t := 3)
      (a := 2 - p) (b := p - 1) (by norm_num) (by norm_num) (by linarith) (by linarith) (by ring)
    have h3 : Real.Gamma 3 = 2 := by
      rw [show (3 : ℝ) = ((2 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
      norm_num
    rw [Real.Gamma_two, h3, Real.one_rpow, one_mul,
      show (2 - p) * 2 + (p - 1) * 3 = p + 1 by ring] at hkey
    have hb : (2 : ℝ) ^ (p - 1) ≤ p := by
      have := rpow_one_add_le_one_add_mul_self (s := 1) (p := p - 1) (by norm_num)
        (by linarith) (by linarith)
      norm_num at this; linarith
    linarith
  | succ N ih =>
    intro p hp1 hp2
    by_cases hp : p ≤ N + 2
    · exact ih p hp1 hp
    push Not at hp
    have hp0 : p ≠ 0 := by linarith
    have hq1 : 1 ≤ p - 1 := by linarith
    have hq2 : p - 1 ≤ N + 2 := by push_cast at hp2; linarith
    have hih := ih (p - 1) hq1 hq2
    rw [sub_add_cancel] at hih
    rw [Real.Gamma_add_one hp0]
    have hpp : (p - 1) ^ (p - 1) ≤ p ^ (p - 1) :=
      Real.rpow_le_rpow (by linarith) (by linarith) (by linarith)
    calc p * Real.Gamma p ≤ p * p ^ (p - 1) := by
          apply mul_le_mul_of_nonneg_left (hih.trans hpp) (by linarith)
      _ = p ^ p := by
          rw [← Real.rpow_one_add' (by linarith) (by linarith)]; ring_nf

lemma Gamma_add_one_le {p : ℝ} (hp : 1 ≤ p) : Real.Gamma (p + 1) ≤ p ^ p := by
  obtain ⟨N, hN⟩ := exists_nat_ge p
  exact Gamma_add_one_le_rpow_self N p hp (by linarith)

/-- A nonnegative variable with exponential tail `μ(W > t) ≤ e^{-t}` has
`𝔼 W^p ≤ p^p` for `p ≥ 1`. -/
lemma lintegral_rpow_le_of_exp_tail {α : Type} [MeasurableSpace α] (μ : Measure α)
    {f : α → ℝ} (hf : Measurable f) (hf0 : ∀ a, 0 ≤ f a)
    (htail : ∀ t : ℝ, 0 < t → μ {a | t < f a} ≤ ENNReal.ofReal (Real.exp (-t)))
    {p : ℝ} (hp : 1 ≤ p) :
    ∫⁻ a, ENNReal.ofReal (f a ^ p) ∂μ ≤ ENNReal.ofReal (p ^ p) := by
  have hp0 : 0 < p := by linarith
  rw [lintegral_rpow_eq_lintegral_meas_lt_mul μ (Filter.Eventually.of_forall hf0)
    hf.aemeasurable hp0]
  have hint : ∫⁻ t in Ioi 0, μ {a | t < f a} * ENNReal.ofReal (t ^ (p - 1)) ≤
      ENNReal.ofReal (Real.Gamma p) := by
    calc ∫⁻ t in Ioi 0, μ {a | t < f a} * ENNReal.ofReal (t ^ (p - 1))
        ≤ ∫⁻ t in Ioi 0, ENNReal.ofReal (Real.exp (-t) * t ^ (p - 1)) := by
          apply lintegral_mono_ae
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          rw [ENNReal.ofReal_mul (Real.exp_pos _).le]
          gcongr
          exact htail t ht
      _ = ENNReal.ofReal (Real.Gamma p) := by
          rw [Real.Gamma_eq_integral hp0, ofReal_integral_eq_lintegral_ofReal
            (Real.GammaIntegral_convergent hp0)]
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          exact mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (le_of_lt ht) _)
  calc ENNReal.ofReal p * ∫⁻ t in Ioi 0, μ {a | t < f a} * ENNReal.ofReal (t ^ (p - 1))
      ≤ ENNReal.ofReal p * ENNReal.ofReal (Real.Gamma p) := by gcongr
    _ = ENNReal.ofReal (Real.Gamma (p + 1)) := by
        rw [← ENNReal.ofReal_mul hp0.le, Real.Gamma_add_one hp0.ne']
    _ ≤ ENNReal.ofReal (p ^ p) := ENNReal.ofReal_le_ofReal (Gamma_add_one_le hp)

open VSPSqrt

variable {n : ℕ} (P : Measure (Vec n)) [IsProbabilityMeasure P] (v : Vec n)

/-- The truncated rescaled square `W = (V² - 12)⁺ / 6` of `V = ⟨v, Y⟩`. -/
noncomputable def W (Y : Vec n) : ℝ := max ((inner ℝ v Y) ^ 2 - 12) 0 / 6

lemma W_nonneg (Y : Vec n) : 0 ≤ W v Y := div_nonneg (le_max_right _ _) (by norm_num)

lemma measurable_W : Measurable (W (n := n) v) := by
  unfold W
  have : Measurable fun Y : Vec n => inner ℝ v Y := (continuous_const.inner continuous_id).measurable
  fun_prop

lemma sq_le (Y : Vec n) : (inner ℝ v Y) ^ 2 ≤ 12 + 6 * W v Y := by
  unfold W
  have := le_max_left ((inner ℝ v Y) ^ 2 - 12) 0
  linarith

lemma W_tail (h : ∀ x : ℝ, 0 < x →
      P {Y | x ≤ |inner ℝ v Y|} ≤ ENNReal.ofReal (Real.exp (2 - x ^ 2 / 6)))
    (t : ℝ) (ht : 0 < t) : P {Y | t < W v Y} ≤ ENNReal.ofReal (Real.exp (-t)) := by
  have hx : 0 < Real.sqrt (12 + 6 * t) := Real.sqrt_pos.mpr (by linarith)
  have hsub : {Y | t < W v Y} ⊆ {Y | Real.sqrt (12 + 6 * t) ≤ |inner ℝ v Y|} := by
    intro Y hY
    simp only [mem_ofPred_eq] at hY ⊢
    have hpos : 0 < W v Y := lt_trans ht hY
    have hW : W v Y = ((inner ℝ v Y) ^ 2 - 12) / 6 := by
      unfold W at hpos ⊢
      rw [max_eq_left]
      by_contra hc
      push Not at hc
      rw [max_eq_right hc.le] at hpos; norm_num at hpos
    rw [hW] at hY
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by linarith)
  calc P {Y | t < W v Y} ≤ P {Y | Real.sqrt (12 + 6 * t) ≤ |inner ℝ v Y|} := measure_mono hsub
    _ ≤ ENNReal.ofReal (Real.exp (2 - Real.sqrt (12 + 6 * t) ^ 2 / 6)) := h _ hx
    _ = ENNReal.ofReal (Real.exp (-t)) := by
        rw [Real.sq_sqrt (by linarith)]; congr 2; ring

lemma enorm_rpow (Y : Vec n) {q : ℝ} (hq : 0 ≤ q) :
    ‖inner ℝ v Y‖ₑ ^ q = ENNReal.ofReal (((inner ℝ v Y) ^ 2) ^ (q / 2)) := by
  rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq, ← sq_abs,
    ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]
  congr 2; push_cast; ring

lemma moment_le (h : ∀ x : ℝ, 0 < x →
      P {Y | x ≤ |inner ℝ v Y|} ≤ ENNReal.ofReal (Real.exp (2 - x ^ 2 / 6)))
    {q : ℝ} (hq : 2 ≤ q) :
    ∫⁻ Y, ‖inner ℝ v Y‖ₑ ^ q ∂P ≤ ENNReal.ofReal ((25 * q) ^ (q / 2)) := by
  set r := q / 2 with hr
  have hr1 : 1 ≤ r := by rw [hr]; linarith
  have hr0 : 0 ≤ r := by linarith
  have hpt : ∀ Y, ‖inner ℝ v Y‖ₑ ^ q ≤
      ENNReal.ofReal (24 ^ r) + ENNReal.ofReal (12 ^ r) * ENNReal.ofReal (W v Y ^ r) := by
    intro Y
    rw [enorm_rpow v Y (by linarith), ← hr, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity)
        (mul_nonneg (by positivity) (Real.rpow_nonneg (W_nonneg v Y) r))]
    apply ENNReal.ofReal_le_ofReal
    have hW := W_nonneg v Y
    have h1 : ((inner ℝ v Y) ^ 2) ^ r ≤ (12 + 6 * W v Y) ^ r :=
      Real.rpow_le_rpow (sq_nonneg _) (sq_le v Y) hr0
    have h2 : (12 + 6 * W v Y) ^ r ≤ (2 * max 12 (6 * W v Y)) ^ r := by
      apply Real.rpow_le_rpow (by positivity) _ hr0
      have := le_max_left (12 : ℝ) (6 * W v Y); have := le_max_right (12 : ℝ) (6 * W v Y)
      linarith
    have h3 : (2 * max 12 (6 * W v Y)) ^ r ≤ 2 ^ r * (12 ^ r + (6 * W v Y) ^ r) := by
      rw [Real.mul_rpow (by norm_num) (by positivity)]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rcases le_total 12 (6 * W v Y) with hc | hc
      · rw [max_eq_right hc]; have : (0:ℝ) ≤ 12 ^ r := by positivity
        linarith
      · rw [max_eq_left hc]; have : (0:ℝ) ≤ (6 * W v Y) ^ r := by positivity
        linarith
    have h4 : 2 ^ r * (12 ^ r + (6 * W v Y) ^ r) = 24 ^ r + 12 ^ r * W v Y ^ r := by
      rw [mul_add, ← Real.mul_rpow (by norm_num) (by norm_num), Real.mul_rpow (by norm_num) hW,
        ← mul_assoc, ← Real.mul_rpow (by norm_num) (by norm_num)]
      norm_num
    linarith
  have hWint := lintegral_rpow_le_of_exp_tail P (measurable_W v) (W_nonneg v)
    (W_tail P v h) hr1
  calc ∫⁻ Y, ‖inner ℝ v Y‖ₑ ^ q ∂P
      ≤ ∫⁻ Y, (ENNReal.ofReal (24 ^ r) + ENNReal.ofReal (12 ^ r) *
          ENNReal.ofReal (W v Y ^ r)) ∂P := lintegral_mono hpt
    _ = ENNReal.ofReal (24 ^ r) + ENNReal.ofReal (12 ^ r) *
          ∫⁻ Y, ENNReal.ofReal (W v Y ^ r) ∂P := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
          lintegral_const_mul]
        exact ENNReal.measurable_ofReal.comp ((measurable_W v).pow_const r)
    _ ≤ ENNReal.ofReal (24 ^ r) + ENNReal.ofReal (12 ^ r) * ENNReal.ofReal (r ^ r) := by
        gcongr
    _ = ENNReal.ofReal (24 ^ r + (12 * r) ^ r) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity)
          (by positivity), Real.mul_rpow (by norm_num) hr0]
    _ ≤ ENNReal.ofReal ((25 * q) ^ r) := by
        apply ENNReal.ofReal_le_ofReal
        have e1 : (24 : ℝ) ^ r ≤ (24 * r) ^ r :=
          Real.rpow_le_rpow (by norm_num) (by nlinarith) hr0
        have e2 : (12 * r) ^ r ≤ (24 * r) ^ r := Real.rpow_le_rpow (by positivity) (by linarith) hr0
        have e3 : 2 * (24 * r) ^ r ≤ 2 ^ r * (24 * r) ^ r := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          simpa using Real.rpow_le_rpow_of_exponent_le (x := 2) (by norm_num) hr1
        have e4 : 2 ^ r * (24 * r) ^ r ≤ (25 * q) ^ r := by
          rw [← Real.mul_rpow (by norm_num) (by positivity)]
          exact Real.rpow_le_rpow (by positivity) (by rw [hr]; nlinarith) hr0
        linarith

lemma aesm : AEStronglyMeasurable (fun Y : Vec n => inner ℝ v Y) P :=
  (continuous_const.inner continuous_id).aestronglyMeasurable

lemma eLpNorm_le_of_two_le (h : ∀ x : ℝ, 0 < x →
      P {Y | x ≤ |inner ℝ v Y|} ≤ ENNReal.ofReal (Real.exp (2 - x ^ 2 / 6)))
    {q : ℝ} (hq : 2 ≤ q) :
    eLpNorm (fun Y => inner ℝ v Y) (ENNReal.ofReal q) P ≤ ENNReal.ofReal (5 * Real.sqrt q) := by
  have hq0 : 0 < q := by linarith
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simpa using hq0) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hq0.le]
  calc (∫⁻ Y, ‖inner ℝ v Y‖ₑ ^ q ∂P) ^ (1 / q)
      ≤ (ENNReal.ofReal ((25 * q) ^ (q / 2))) ^ (1 / q) :=
        ENNReal.rpow_le_rpow (moment_le P v h hq) (by positivity)
    _ = ENNReal.ofReal (5 * Real.sqrt q) := by
        rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
          ← Real.rpow_mul (by positivity)]
        congr 1
        rw [show q / 2 * (1 / q) = 1 / 2 by field_simp, ← Real.sqrt_eq_rpow,
          Real.sqrt_mul (by norm_num), show (25 : ℝ) = 5 ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]

lemma eLpNorm_two_le (h : ∀ x : ℝ, 0 < x →
      P {Y | x ≤ |inner ℝ v Y|} ≤ ENNReal.ofReal (Real.exp (2 - x ^ 2 / 6))) :
    eLpNorm (fun Y => inner ℝ v Y) (ENNReal.ofReal 2) P ≤ ENNReal.ofReal 5 := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simp) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (by norm_num)]
  have hWint := lintegral_rpow_le_of_exp_tail P (measurable_W v) (W_nonneg v)
    (W_tail P v h) (le_refl 1)
  simp only [Real.rpow_one] at hWint
  have hint : ∫⁻ Y, ‖inner ℝ v Y‖ₑ ^ (2 : ℝ) ∂P ≤ ENNReal.ofReal 18 := by
    calc ∫⁻ Y, ‖inner ℝ v Y‖ₑ ^ (2 : ℝ) ∂P
        ≤ ∫⁻ Y, (ENNReal.ofReal 12 + ENNReal.ofReal 6 * ENNReal.ofReal (W v Y)) ∂P := by
          apply lintegral_mono; intro Y
          dsimp only
          rw [enorm_rpow v Y (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
            ← ENNReal.ofReal_add (by norm_num) (by have := W_nonneg v Y; positivity)]
          apply ENNReal.ofReal_le_ofReal
          norm_num
          exact sq_le v Y
      _ = ENNReal.ofReal 12 + ENNReal.ofReal 6 * ∫⁻ Y, ENNReal.ofReal (W v Y) ∂P := by
          rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
            lintegral_const_mul]
          exact ENNReal.measurable_ofReal.comp (measurable_W v)
      _ ≤ ENNReal.ofReal 12 + ENNReal.ofReal 6 * ENNReal.ofReal 1 := by
          gcongr
      _ = ENNReal.ofReal 18 := by
          rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
          norm_num
  calc (∫⁻ Y, ‖inner ℝ v Y‖ₑ ^ (2 : ℝ) ∂P) ^ (1 / (2 : ℝ))
      ≤ (ENNReal.ofReal 18) ^ (1 / (2 : ℝ)) := ENNReal.rpow_le_rpow hint (by norm_num)
    _ ≤ ENNReal.ofReal 5 := by
        rw [ENNReal.ofReal_rpow_of_nonneg (by norm_num) (by norm_num)]
        apply ENNReal.ofReal_le_ofReal
        rw [← Real.sqrt_eq_rpow, Real.sqrt_le_left (by norm_num)]
        norm_num

end VSPSqrt.Lemma51Aux

open VSPSqrt in
theorem solution (n : ℕ) (P : Measure (Vec n)) [IsProbabilityMeasure P]
    (h : ∀ v : Vec n, ‖v‖ = 1 → ∀ x : ℝ, 0 < x →
      P {Y | x ≤ |inner ℝ v Y|} ≤ ENNReal.ofReal (Real.exp (2 - x ^ 2 / 6))) :
    IsSG P 5 := by
  intro v hv q hq
  rcases le_or_gt 2 q with hq2 | hq2
  · exact VSPSqrt.Lemma51Aux.eLpNorm_le_of_two_le P v (h v hv) hq2
  · calc eLpNorm (fun Y => inner ℝ v Y) (ENNReal.ofReal q) P
        ≤ eLpNorm (fun Y => inner ℝ v Y) (ENNReal.ofReal 2) P :=
          eLpNorm_le_eLpNorm_of_exponent_le (ENNReal.ofReal_le_ofReal hq2.le)
            (VSPSqrt.Lemma51Aux.aesm P v)
      _ ≤ ENNReal.ofReal 5 := VSPSqrt.Lemma51Aux.eLpNorm_two_le P v (h v hv)
      _ ≤ ENNReal.ofReal (5 * Real.sqrt q) := by
          apply ENNReal.ofReal_le_ofReal
          have : 1 ≤ Real.sqrt q := by rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
          linarith
