-- Prove2me | solution 1 for ChoresWMMS.reduced_alpha_minimizer
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T03:33:12.698814+00:00
-- url     : https://prove2.me/submissions/a011eefa-8936-4ef5-bc25-0e0129f3ccc1

import Mathlib

open Real

namespace ChoresWMMS.RAM

noncomputable def H (y : ℝ) : ℝ := (1 + y) * Real.exp ((2 + Real.log y) / y - 1)

noncomputable def k (y : ℝ) : ℝ := y ^ 2 - (1 + y) * (1 + Real.log y)

lemma k_neg {x : ℝ} (h1 : 1 ≤ x) (h2 : x ≤ 2) : k x < 0 := by
  unfold k
  have hx : 0 < x := by linarith
  have hl : 1 - x⁻¹ ≤ Real.log x := Real.one_sub_inv_le_log_of_pos hx
  have h3 : (1 + x) * (2 - x⁻¹) ≤ (1 + x) * (1 + Real.log x) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have h4 : (1 + x) * (2 - x⁻¹) = 2 + 2 * x - 1 - x⁻¹ := by field_simp; ring
  have h5 : x ^ 2 - 2 * x - 1 + x⁻¹ < 0 := by
    have : x * (x ^ 2 - 2 * x - 1 + x⁻¹) = x ^ 3 - 2 * x ^ 2 - x + 1 := by field_simp
    have h6 : x ^ 3 - 2 * x ^ 2 - x + 1 < 0 := by
      nlinarith [mul_nonneg (show 0 ≤ x ^ 2 - 1 by nlinarith) (show 0 ≤ 2 - x by linarith)]
    by_contra hc
    push Not at hc
    nlinarith
  linarith

lemma k_strict {a b : ℝ} (ha : 2 ≤ a) (hab : a < b) : k a < k b := by
  unfold k
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have hl : Real.log b - Real.log a ≤ (b - a) / a := by
    rw [← Real.log_div hb0.ne' ha0.ne']
    have := Real.log_le_sub_one_of_pos (div_pos hb0 ha0)
    have e : b / a - 1 = (b - a) / a := by field_simp
    linarith
  have hla : Real.log a ≤ a - 1 := Real.log_le_sub_one_of_pos ha0
  have hd : 0 < b - a := by linarith
  set q := (b - a) / a with hq
  have hq0 : 0 < q := div_pos hd ha0
  have hqa : q * a = b - a := by rw [hq]; field_simp
  -- k b - k a = (b-a)(a+b) - (b-a) - (1+b)(log b - log a) - (b-a) log a
  have key : (b ^ 2 - (1 + b) * (1 + Real.log b)) - (a ^ 2 - (1 + a) * (1 + Real.log a)) =
      (b - a) * (a + b) - (b - a) - (1 + b) * (Real.log b - Real.log a) - (b - a) * Real.log a := by ring
  have h1 : (1 + b) * (Real.log b - Real.log a) ≤ (1 + b) * q :=
    mul_le_mul_of_nonneg_left hl (by linarith)
  have h2 : (b - a) * Real.log a ≤ (b - a) * (a - 1) := mul_le_mul_of_nonneg_left hla hd.le
  -- (1+b) q = (b-a)(1+b)/a ; need (b-a)[(a+b) - 1 - (a-1)] > (1+b) q = (b-a)(1+b)/a
  have h3 : (1 + b) * q * a = (b - a) * (1 + b) := by rw [mul_assoc, mul_comm q a, ← mul_assoc]; nlinarith [hqa]
  have h4 : (1 + b) * q < (b - a) * b := by
    have hab' : 1 + b < b * a := by nlinarith
    have : (b - a) * (1 + b) < (b - a) * (b * a) := mul_lt_mul_of_pos_left hab' hd
    nlinarith
  nlinarith

lemma H_deriv {x : ℝ} (hx : 0 < x) :
    HasDerivAt H (H x * (k x / (x ^ 2 * (1 + x)))) x := by
  have hx0 : x ≠ 0 := hx.ne'
  have hq : HasDerivAt (fun y => (2 + Real.log y) / y - 1)
      (((0 + x⁻¹) * x - (2 + Real.log x) * 1) / x ^ 2 - 0) x :=
    ((((hasDerivAt_const x (2:ℝ)).add (Real.hasDerivAt_log hx0)).div (hasDerivAt_id x) hx0)).sub
      (hasDerivAt_const x (1:ℝ))
  have h := ((hasDerivAt_id' x).const_add (1:ℝ)).mul (hq.exp)
  refine h.congr_deriv ?_
  have h1x : (1 + x) ≠ 0 := by linarith
  unfold H k
  field_simp
  ring

end ChoresWMMS.RAM

open ChoresWMMS.RAM

theorem solution :
    ∃ xs : ℝ, 2 < xs ∧ xs < 3 ∧ xs ^ 2 = (1 + xs) * (1 + Real.log xs) ∧
      (∀ y : ℝ, 1 < y → y ^ 2 = (1 + y) * (1 + Real.log y) → y = xs) ∧
      ∀ x : ℝ, 1 < x → x ≠ xs →
        (1 + xs) * Real.exp ((2 + Real.log xs) / xs - 1) < (1 + x) * Real.exp ((2 + Real.log x) / x - 1) := by
  have hk2 : k 2 < 0 := k_neg (by norm_num) le_rfl
  have hk3 : 0 < k 3 := by
    unfold k
    have : Real.log 3 < 5 / 4 := by
      rw [Real.log_lt_iff_lt_exp (by norm_num)]
      have he := Real.exp_one_gt_d9
      have h1 : (1 / 4 : ℝ) + 1 ≤ Real.exp (1 / 4) := Real.add_one_le_exp _
      have : Real.exp (5 / 4) = Real.exp 1 * Real.exp (1 / 4) := by rw [← Real.exp_add]; norm_num
      rw [this]; nlinarith
    nlinarith
  have hcont : ContinuousOn k (Set.Icc 2 3) := by
    unfold k
    apply ContinuousOn.sub (by fun_prop)
    apply ContinuousOn.mul (by fun_prop)
    apply ContinuousOn.add continuousOn_const
    exact Real.continuousOn_log.mono (fun x hx => by
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]; have := hx.1; linarith)
  obtain ⟨xs, hxsm, hxs⟩ := intermediate_value_Icc (by norm_num : (2:ℝ) ≤ 3) hcont ⟨hk2.le, hk3.le⟩
  have hxs2 : 2 < xs := by
    rcases eq_or_lt_of_le hxsm.1 with h | h
    · rw [← h] at hxs; linarith
    · exact h
  have hxs3 : xs < 3 := by
    rcases eq_or_lt_of_le hxsm.2 with h | h
    · rw [h] at hxs; linarith
    · exact h
  have hxs0 : 0 < xs := by linarith
  -- sign of k
  have kneg : ∀ x, 1 < x → x < xs → k x < 0 := by
    intro x hx1 hx2
    rcases le_or_gt x 2 with h | h
    · exact k_neg hx1.le h
    · have := k_strict h.le hx2; linarith
  have kpos : ∀ x, xs < x → 0 < k x := by
    intro x hx
    have := k_strict hxs2.le hx; linarith
  have hderiv : ∀ x, 0 < x → HasDerivAt H (H x * (k x / (x ^ 2 * (1 + x)))) x := fun x hx => H_deriv hx
  have Hpos : ∀ x, 0 < x → 0 < H x := fun x hx => by unfold H; have := Real.exp_pos ((2 + Real.log x) / x - 1); positivity
  have hcontH : ∀ s : Set ℝ, (∀ x ∈ s, 0 < x) → ContinuousOn H s := fun s hs x hx =>
    (hderiv x (hs x hx)).continuousAt.continuousWithinAt
  have anti : StrictAntiOn H (Set.Icc 1 xs) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc 1 xs)
      (hcontH _ (fun x hx => by have := hx.1; linarith))
    intro x hx
    rw [interior_Icc] at hx
    have hx0 : 0 < x := by linarith [hx.1]
    rw [(hderiv x hx0).deriv]
    have := kneg x hx.1 hx.2
    have hp := Hpos x hx0
    have : k x / (x ^ 2 * (1 + x)) < 0 := div_neg_of_neg_of_pos this (by positivity)
    exact mul_neg_of_pos_of_neg hp this
  have mono : StrictMonoOn H (Set.Ici xs) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici xs)
      (hcontH _ (fun x hx => by have : xs ≤ x := hx; linarith))
    intro x hx
    rw [interior_Ici] at hx
    have hx0 : 0 < x := by have : xs < x := hx; linarith
    rw [(hderiv x hx0).deriv]
    have := kpos x hx
    have hp := Hpos x hx0
    exact mul_pos hp (div_pos this (by positivity))
  refine ⟨xs, hxs2, hxs3, ?_, ?_, ?_⟩
  · unfold k at hxs; linarith
  · intro y hy hyk
    have hk0 : k y = 0 := by unfold k; linarith
    rcases lt_trichotomy y xs with h | h | h
    · have := kneg y hy h; linarith
    · exact h
    · have := kpos y h; linarith
  · intro x hx hne
    show H xs < H x
    rcases lt_or_gt_of_ne hne with h | h
    · exact anti ⟨hx.le, h.le⟩ ⟨by linarith, le_rfl⟩ h
    · exact mono (Set.mem_Ici.mpr le_rfl) (show xs ≤ x from h.le) h
