-- Prove2me | solution 1 for AccelScal.UCMonopoly.rstar_closed_form_no_accel
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:13:53.175633+00:00
-- url     : https://prove2.me/submissions/4949dd73-71ab-4e9f-a656-b87bd32e38a6

import Mathlib
import Definitions.hex_76.hex_a8.Def_AccelScal_UCMonopoly_Setting

open AccelScal.UCMonopoly MeasureTheory ProbabilityTheory Set

private lemma expMeasure_integral_pos {a : ℝ} (ha : 0 < a) (f : ℝ → ℝ) :
    (∫ t, f t ∂expMeasure a) = ∫ t in Ioi (0 : ℝ), a * Real.exp (-a * t) * f t := by
  change (∫ t, f t ∂volume.withDensity (exponentialPDF a)) = _
  have hm : Measurable (exponentialPDF a) := (measurable_exponentialPDFReal a).ennreal_ofReal
  rw [integral_withDensity_eq_integral_toReal_smul hm
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
    ← integral_Ici_eq_integral_Ioi, ← integral_indicator measurableSet_Ici]
  apply integral_congr_ae
  filter_upwards with t
  by_cases ht : 0 ≤ t
  · rw [indicator_of_mem (mem_Ici.mpr ht), exponentialPDF_of_nonneg ht,
      ENNReal.toReal_ofReal (mul_pos ha (Real.exp_pos _)).le, smul_eq_mul, neg_mul]
  · rw [indicator_of_notMem (mt mem_Ici.mp ht), exponentialPDF_of_neg (lt_of_not_ge ht),
      ENNReal.toReal_zero, zero_smul]

private lemma expected_net_payoff {a r : ℝ} (ha : 0 < a) (hr : 0 < r) (u x : ℝ) :
    (∫ τ, (Real.exp (-r * τ) * u - x * ∫ t in (0 : ℝ)..τ, Real.exp (-r * t))
      ∂expMeasure a) = (a * u - x) / (a + r) := by
  have har := add_pos ha hr
  have hsplit (τ : ℝ) :
      a * Real.exp (-a * τ) * (Real.exp (-r * τ) * u -
          x * ∫ t in (0 : ℝ)..τ, Real.exp (-r * t)) =
        (a * (u + x / r)) * Real.exp (-(a + r) * τ) - (a * (x / r)) * Real.exp (-a * τ) := by
    rw [intervalIntegral.integral_comp_mul_left Real.exp (neg_ne_zero.mpr hr.ne'),
      integral_exp, mul_zero, Real.exp_zero, smul_eq_mul,
      show -(a + r) * τ = -a * τ + -r * τ by ring, Real.exp_add]
    ring
  rw [expMeasure_integral_pos ha]
  simp_rw [hsplit]
  rw [integral_sub ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr har) 0).const_mul _)
      ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha) 0).const_mul _),
    integral_const_mul, integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr har),
    integral_exp_mul_Ioi (neg_lt_zero.mpr ha)]
  simp only [mul_zero, Real.exp_zero, neg_div_neg_eq]
  field_simp
  ring

private lemma strict_peak (T : Tech) (hb : T.β < 1) (hk : 0 < T.A * T.β * T.η)
    {z x : ℝ} (hz : 1 ≤ z) (hroot : T.A * T.β * T.η * z ^ (T.β - 1) = 1)
    (hx : 1 ≤ x) (hne : x ≠ z) :
    T.η * T.u x - x < T.η * T.u z - z := by
  let f := fun y : ℝ => T.η * T.u y - y
  have hd (y : ℝ) (hy : 0 < y) :
      HasDerivAt f (T.A * T.β * T.η * y ^ (T.β - 1) - 1) y := by
    have hp := Real.hasDerivAt_rpow_const (p := T.β) (Or.inl hy.ne')
    rw [show T.A * T.β * T.η * y ^ (T.β - 1) =
      T.η * (T.A * (T.β * y ^ (T.β - 1))) by ring]
    exact ((hp.const_mul T.A).const_mul T.η).sub (hasDerivAt_id' y)
  have hz' := lt_of_lt_of_le zero_lt_one hz
  rcases lt_or_gt_of_ne hne with h | h
  · have hinc : StrictMonoOn f (Icc 1 z) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
      · exact fun y hy => (hd y (zero_lt_one.trans_le hy.1)).continuousAt.continuousWithinAt
      rw [interior_Icc]
      intro y hy
      have hy' := zero_lt_one.trans hy.1
      rw [(hd y hy').deriv, sub_pos]
      exact hroot.symm.trans_lt (mul_lt_mul_of_pos_left
        (Real.rpow_lt_rpow_of_neg hy' hy.2 (sub_neg.mpr hb)) hk)
    exact hinc ⟨hx, h.le⟩ ⟨hz, le_rfl⟩ h
  · have hdec : StrictAntiOn f (Ici z) := by
      apply strictAntiOn_of_deriv_neg (convex_Ici _)
      · exact fun y hy => (hd y (hz'.trans_le hy)).continuousAt.continuousWithinAt
      rw [interior_Ici]
      intro y hy
      rw [(hd y (hz'.trans hy)).deriv, sub_neg]
      exact (mul_lt_mul_of_pos_left
        (Real.rpow_lt_rpow_of_neg hz' hy (sub_neg.mpr hb)) hk).trans_eq hroot
    exact hdec (mem_Ici.mpr le_rfl) (mem_Ici.mpr h.le) h

theorem solution (T : Tech) (hT : T.Standing) (r : ℝ) (hr : 0 < r)
    (hγ : T.γ = 0) (hβ : 0 < T.β) (hint : 1 ≤ T.A * T.β * T.η) :
    RstarUC T r = {(1 / (T.A * T.β * T.η)) ^ (1 / (T.β - 1))} := by
  obtain ⟨hA, hη, _, hb, _⟩ := hT
  let z := (1 / (T.A * T.β * T.η)) ^ (1 / (T.β - 1))
  have hk := mul_pos (mul_pos hA hβ) hη
  have hroot : T.A * T.β * T.η * z ^ (T.β - 1) = 1 := by
    dsimp [z]
    rw [one_div, one_div, Real.rpow_inv_rpow (inv_pos.mpr hk).le (sub_neg.mpr hb).ne,
      mul_inv_cancel₀ hk.ne']
  have hz : z ∈ Icc 1 T.Rbar := by
    have heq : z = (T.A * T.β * T.η) ^ (1 / (1 - T.β)) := by
      dsimp [z]
      rw [one_div, ← Real.rpow_neg_eq_inv_rpow, ← div_neg, neg_sub]
    have hd := (one_div_pos.mpr (sub_pos.mpr hb)).le
    rw [heq, Tech.Rbar, hγ, add_zero]
    exact ⟨Real.one_le_rpow hint hd, Real.rpow_le_rpow hk.le
      (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hA.le hb.le) hη.le) hd⟩
  have hval (x : ℝ) : ucPayoff T r x = (T.η * T.u x - x) / (T.η + r) := by
    rw [ucPayoff, show T.lam x = T.η by simp [Tech.lam, hγ]]
    exact expected_net_payoff hη hr (T.u x) x
  have hbest (x : ℝ) (hx : x ∈ Icc 1 T.Rbar) (hne : x ≠ z) :
      ucPayoff T r x < ucPayoff T r z := by
    rw [hval, hval]
    exact div_lt_div_of_pos_right (strict_peak T hb hk hz.1 hroot hx.1 hne) (add_pos hη hr)
  apply Set.eq_singleton_iff_unique_mem.mpr
  refine ⟨⟨hz, ?_⟩, ?_⟩
  · intro x hx
    by_cases h : x = z
    · exact le_of_eq (congrArg (ucPayoff T r) h)
    · exact (hbest x hx h).le
  · rintro x ⟨hx, hmax⟩
    by_contra hne
    exact (hbest x hx hne).not_ge (hmax z hz)
