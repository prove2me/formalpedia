-- Prove2me | solution 1 for PerishableInventory.fixed_root_facts
-- status  : ACCEPTED   (prove)
-- author  : @Ming Hu
-- created : 2026-12-13T18:49:24.279754+00:00
-- url     : https://prove2.me/submissions/6b595767-cec4-4fd6-989f-1cb38f9ac35c

import Mathlib

/-! Prove2Me item `PerishableInventory.fixed_root_facts`.
psi(x) = e (1 - x) x^(x/(1-x)) equals exp (frf_f x) on (0,1), and frf_f has derivative
log x / (1 - x)^2 < 0, so psi is strictly decreasing there. Existence uses the IVT on
[1/4, 1 - c/(2e)]. The digits follow from frf_f a > 0 > frf_f b at a = 0.3515804 and
b = 0.351580476, certified with the log series, e bounds and log 2 bounds. -/
noncomputable def frf_f (x : ℝ) : ℝ := 1 + Real.log (1 - x) + x / (1 - x) * Real.log x

lemma frf_hasDerivAt (x : ℝ) (h0 : 0 < x) (h1 : x < 1) :
    HasDerivAt frf_f (Real.log x / (1 - x) ^ 2) x := by
  have hx0 : x ≠ 0 := h0.ne'
  have hx1 : (1 - x) ≠ 0 := by
    have : 0 < 1 - x := by linarith
    exact this.ne'
  have d1 : HasDerivAt (fun y : ℝ => 1 - y) (-1) x := by
    simpa using (hasDerivAt_id' (x := x)).const_sub 1
  have d2 : HasDerivAt (fun y : ℝ => Real.log (1 - y)) ((-1) / (1 - x)) x := d1.log hx1
  have d3 : HasDerivAt (fun y : ℝ => y / (1 - y)) ((1 * (1 - x) - x * (-1)) / (1 - x) ^ 2) x :=
    (hasDerivAt_id' (x := x)).div d1 hx1
  have d4 : HasDerivAt (fun y : ℝ => Real.log y) x⁻¹ x := Real.hasDerivAt_log hx0
  have h := (d2.const_add 1).fun_add (d3.fun_mul d4)
  have hv : -1 / (1 - x) + ((1 * (1 - x) - x * -1) / (1 - x) ^ 2 * Real.log x + x / (1 - x) * x⁻¹)
      = Real.log x / (1 - x) ^ 2 := by
    field_simp
    ring
  rw [hv] at h
  exact h

lemma frf_strictAntiOn : StrictAntiOn frf_f (Set.Ioo 0 1) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioo 0 1)
  · intro x hx
    exact (frf_hasDerivAt x hx.1 hx.2).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioo] at hx
    rw [(frf_hasDerivAt x hx.1 hx.2).deriv]
    apply div_neg_of_neg_of_pos (Real.log_neg hx.1 hx.2)
    have : 0 < 1 - x := by linarith [hx.2]
    positivity

lemma frf_psi_eq (x : ℝ) (h0 : 0 < x) (h1 : x < 1) :
    Real.exp 1 * (1 - x) * x ^ (x / (1 - x)) = Real.exp (frf_f x) := by
  have h1' : 0 < 1 - x := by linarith
  rw [Real.rpow_def_of_pos h0, frf_f, Real.exp_add, Real.exp_add, Real.exp_log h1',
    mul_comm (Real.log x)]

lemma frf_f_quarter_pos : 0 < frf_f (1 / 4) := by
  have h34 : Real.log (3 / 4) = Real.log 3 - 2 * Real.log 2 := by
    rw [Real.log_div (by norm_num) (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.log_pow]
    push_cast
    ring
  have h14 : Real.log (1 / 4) = -(2 * Real.log 2) := by
    rw [one_div, Real.log_inv, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    push_cast
    ring
  have e1 : (1 : ℝ) - 1 / 4 = 3 / 4 := by norm_num
  have e2 : (1 / 4 : ℝ) / (1 - 1 / 4) = 1 / 3 := by norm_num
  rw [frf_f, e2, e1, h34, h14]
  linarith [Real.log_two_lt_d9, Real.log_three_gt_d9]

lemma frf_exists (c : ℝ) (hc0 : 0 < c) (hc1 : c ≤ 1) :
    ∃ x : ℝ, (0 < x ∧ x < 1) ∧ Real.exp 1 * (1 - x) * x ^ (x / (1 - x)) = c := by
  have he : 2 < Real.exp 1 := Real.exp_one_gt_two
  have hepos : 0 < Real.exp 1 := Real.exp_pos 1
  set x1 : ℝ := 1 - c / (2 * Real.exp 1) with hx1
  have hq : c / (2 * Real.exp 1) ≤ 1 / 4 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hqpos : 0 < c / (2 * Real.exp 1) := by positivity
  have hx1a : (1 : ℝ) / 4 ≤ x1 := by rw [hx1]; linarith
  have hx1b : x1 < 1 := by rw [hx1]; linarith
  have hcont : ContinuousOn (fun x : ℝ => Real.exp 1 * (1 - x) * x ^ (x / (1 - x)))
      (Set.Icc (1 / 4) x1) := by
    have hf : ContinuousOn (fun x : ℝ => Real.exp (frf_f x)) (Set.Icc (1 / 4) x1) := by
      intro x hx
      have h0 : 0 < x := by linarith [hx.1]
      have h1 : x < 1 := by linarith [hx.2]
      exact (frf_hasDerivAt x h0 h1).continuousAt.rexp.continuousWithinAt
    refine hf.congr ?_
    intro x hx
    exact frf_psi_eq x (by linarith [hx.1]) (by linarith [hx.2])
  have hψa : c ≤ Real.exp 1 * (1 - 1 / 4) * (1 / 4 : ℝ) ^ ((1 / 4) / (1 - 1 / 4) : ℝ) := by
    rw [frf_psi_eq (1 / 4) (by norm_num) (by norm_num)]
    have := Real.add_one_le_exp (frf_f (1 / 4))
    linarith [frf_f_quarter_pos]
  have hψb : Real.exp 1 * (1 - x1) * x1 ^ (x1 / (1 - x1)) ≤ c := by
    have hx1pos : 0 ≤ x1 := by linarith
    have hpow : x1 ^ (x1 / (1 - x1)) ≤ 1 :=
      Real.rpow_le_one hx1pos hx1b.le (div_nonneg hx1pos (by linarith))
    have hsub : 1 - x1 = c / (2 * Real.exp 1) := by rw [hx1]; ring
    have hmul : Real.exp 1 * (1 - x1) = c / 2 := by
      rw [hsub]
      field_simp
    rw [hmul]
    have hpow0 : 0 ≤ x1 ^ (x1 / (1 - x1)) := Real.rpow_nonneg hx1pos _
    nlinarith
  obtain ⟨x, hxI, hxc⟩ := intermediate_value_Icc' hx1a hcont ⟨hψb, hψa⟩
  exact ⟨x, ⟨by linarith [hxI.1], by linarith [hxI.2]⟩, hxc⟩

lemma frf_log_series (q : ℝ) (n : ℕ) (h0 : 0 < q) (h1 : q ≤ 1) :
    -(∑ i ∈ Finset.range n, (1 - q) ^ (i + 1) / (i + 1)) - (1 - q) ^ (n + 1) / q ≤ Real.log q ∧
    Real.log q ≤ -(∑ i ∈ Finset.range n, (1 - q) ^ (i + 1) / (i + 1)) + (1 - q) ^ (n + 1) / q := by
  have hnn : (0 : ℝ) ≤ 1 - q := by linarith
  have hx : |1 - q| < 1 := by rw [abs_of_nonneg hnn]; linarith
  have h := Real.abs_log_sub_add_sum_range_le hx n
  rw [abs_of_nonneg hnn, sub_sub_cancel, abs_le] at h
  constructor <;> linarith [h.1, h.2]

lemma frf_LA : (-0.12636444195 : ℝ) ≤ Real.log ((1 - 3515804 / 10000000) * 2.7182818283 / 2) := by
  refine le_trans ?_ (frf_log_series _ 12 (by norm_num) (by norm_num)).1
  norm_num [Finset.sum_range_succ]

lemma frf_LB : (-0.04531685995 : ℝ) ≤ Real.log (3515804 / 10000000 * 2.7182818283) := by
  refine le_trans ?_ (frf_log_series _ 8 (by norm_num) (by norm_num)).1
  norm_num [Finset.sum_range_succ]

lemma frf_UC : Real.log ((1 - 351580476 / 1000000000) * 2.7182818286 / 2) ≤ (-0.12636455903 : ℝ) := by
  refine le_trans (frf_log_series _ 12 (by norm_num) (by norm_num)).2 ?_
  norm_num [Finset.sum_range_succ]

lemma frf_UD : Real.log (351580476 / 1000000000 * 2.7182818286) ≤ (-0.04531664367 : ℝ) := by
  refine le_trans (frf_log_series _ 8 (by norm_num) (by norm_num)).2 ?_
  norm_num [Finset.sum_range_succ]

lemma frf_f_decomp (a : ℝ) (h0 : 0 < a) (h1 : a < 1) :
    frf_f a = Real.log ((1 - a) * Real.exp 1 / 2) + Real.log 2
      + a / (1 - a) * Real.log (a * Real.exp 1) - a / (1 - a) := by
  have h1' : (1 - a) ≠ 0 := (show 0 < 1 - a by linarith).ne'
  have he : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
  rw [Real.log_div (mul_ne_zero h1' he) (by norm_num), Real.log_mul h1' he,
    Real.log_mul h0.ne' he, Real.log_exp, frf_f]
  ring

lemma frf_fa_pos : 0 < frf_f (3515804 / 10000000) := by
  rw [frf_f_decomp _ (by norm_num) (by norm_num)]
  have he := Real.exp_one_gt_d9
  have h2 := Real.log_two_gt_d9
  have hA : Real.log ((1 - 3515804 / 10000000) * 2.7182818283 / 2) <
      Real.log ((1 - 3515804 / 10000000) * Real.exp 1 / 2) := by
    apply Real.log_lt_log (by norm_num)
    linarith
  have hB : Real.log (3515804 / 10000000 * 2.7182818283) <
      Real.log (3515804 / 10000000 * Real.exp 1) := by
    apply Real.log_lt_log (by norm_num)
    linarith
  have hr : (3515804 / 10000000 : ℝ) / (1 - 3515804 / 10000000) = 878951 / 1621049 := by
    norm_num
  rw [hr]
  linarith [frf_LA, frf_LB]

lemma frf_fb_neg : frf_f (351580476 / 1000000000) < 0 := by
  rw [frf_f_decomp _ (by norm_num) (by norm_num)]
  have he := Real.exp_one_lt_d9
  have h2 := Real.log_two_lt_d9
  have hC : Real.log ((1 - 351580476 / 1000000000) * Real.exp 1 / 2) <
      Real.log ((1 - 351580476 / 1000000000) * 2.7182818286 / 2) := by
    apply Real.log_lt_log (by positivity)
    linarith
  have hD : Real.log (351580476 / 1000000000 * Real.exp 1) <
      Real.log (351580476 / 1000000000 * 2.7182818286) := by
    apply Real.log_lt_log (by positivity)
    linarith
  have hr : (351580476 / 1000000000 : ℝ) / (1 - 351580476 / 1000000000) =
      87895119 / 162104881 := by
    norm_num
  rw [hr]
  linarith [frf_UC, frf_UD]

lemma frf_digits (x : ℝ) (h0 : 0 < x) (h1 : x < 1)
    (hx : Real.exp 1 * (1 - x) * x ^ (x / (1 - x)) = 1) :
    ((351580 : ℝ) / 1000000 < x ∧ x < 351581 / 1000000) ∧
      ((1542211 : ℝ) / 1000000 < 1 / (1 - x) ∧ 1 / (1 - x) < 1542212 / 1000000) ∧
      ((182677 : ℝ) / 10000 < 1 / (3 * x - 1) ∧ 1 / (3 * x - 1) < 182678 / 10000) := by
  rw [frf_psi_eq x h0 h1, Real.exp_eq_one_iff] at hx
  have hmem : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨h0, h1⟩
  have ha : (3515804 / 10000000 : ℝ) < x := by
    have hamem : (3515804 / 10000000 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by
      constructor <;> norm_num
    apply (frf_strictAntiOn.lt_iff_gt hmem hamem).1
    rw [hx]
    exact frf_fa_pos
  have hb : x < 351580476 / 1000000000 := by
    have hbmem : (351580476 / 1000000000 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by
      constructor <;> norm_num
    apply (frf_strictAntiOn.lt_iff_gt hbmem hmem).1
    rw [hx]
    exact frf_fb_neg
  have h1x : 0 < 1 - x := by linarith
  have h3x : 0 < 3 * x - 1 := by linarith
  refine ⟨⟨by linarith, by linarith⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [lt_div_iff₀ h1x]; linarith
  · rw [div_lt_iff₀ h1x]; linarith
  · rw [lt_div_iff₀ h3x]; linarith
  · rw [div_lt_iff₀ h3x]; linarith

theorem solution :
    (∀ c : ℝ, 0 < c → c ≤ 1 →
      ∃! x : ℝ, (0 < x ∧ x < 1) ∧ Real.exp 1 * (1 - x) * x ^ (x / (1 - x)) = c) ∧
    ∀ x : ℝ, 0 < x → x < 1 → Real.exp 1 * (1 - x) * x ^ (x / (1 - x)) = 1 →
      ((351580 : ℝ) / 1000000 < x ∧ x < 351581 / 1000000) ∧
        ((1542211 : ℝ) / 1000000 < 1 / (1 - x) ∧ 1 / (1 - x) < 1542212 / 1000000) ∧
        ((182677 : ℝ) / 10000 < 1 / (3 * x - 1) ∧ 1 / (3 * x - 1) < 182678 / 10000) := by
  refine ⟨fun c hc0 hc1 => ?_, fun x h0 h1 hx => frf_digits x h0 h1 hx⟩
  obtain ⟨x, hx, hxc⟩ := frf_exists c hc0 hc1
  refine ⟨x, ⟨hx, hxc⟩, ?_⟩
  rintro y ⟨hy, hyc⟩
  rw [frf_psi_eq y hy.1 hy.2] at hyc
  rw [frf_psi_eq x hx.1 hx.2] at hxc
  have hfe : frf_f y = frf_f x := by
    rw [← hxc] at hyc
    exact Real.exp_injective hyc
  exact frf_strictAntiOn.injOn ⟨hy.1, hy.2⟩ ⟨hx.1, hx.2⟩ hfe
