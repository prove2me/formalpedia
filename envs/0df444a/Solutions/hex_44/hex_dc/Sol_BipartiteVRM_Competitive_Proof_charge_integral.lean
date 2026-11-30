-- Prove2me | solution 1 for BipartiteVRM.Competitive.Proof.charge_integral
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T05:07:14.30058+00:00
-- url     : https://prove2.me/submissions/4928687c-dc99-4d96-96fa-09173e59fd7c

import Definitions.hex_9e.hex_c2.Def_BipartiteVRM_Competitive_Specifications

set_option autoImplicit false

open Classical MeasureTheory Set

theorem CALC_interval_integral (b L c : ℝ) (m : ℕ) (hL : 0 < L) (hm : 1 ≤ m) :
    ∫ t in (b + L / m)..(b + L), c / (t - b) = c * Real.log m := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hLm : 0 < L / m := div_pos hL hm'
  rw [intervalIntegral.integral_comp_sub_right (fun x => c / x) b]
  simp only [add_sub_cancel_left]
  simp_rw [div_eq_mul_inv c]
  rw [intervalIntegral.integral_const_mul, integral_inv_of_pos hLm hL]
  congr 2
  field_simp

theorem solution (b L c : ℝ) (m : ℕ) (hL : 0 ≤ L) (hc : 0 ≤ c) (hm : 1 ≤ m) :
    ∫⁻ t, ENNReal.ofReal (if b < t ∧ t ≤ b + L then min 1 (c / (t - b)) else 0) ≤
      ENNReal.ofReal (L / m + c * Real.log m) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hlog : 0 ≤ Real.log m := Real.log_nonneg (by exact_mod_cast hm)
  rcases hL.eq_or_lt with hL0 | hLpos
  · subst hL0
    have : (fun t : ℝ => ENNReal.ofReal (if b < t ∧ t ≤ b + 0 then min 1 (c / (t - b)) else 0))
        = fun _ => 0 := by
      funext t
      rw [if_neg (by intro h; linarith [h.1, h.2])]
      simp
    rw [this, lintegral_zero]
    exact bot_le
  have hLm : 0 < L / m := div_pos hLpos hm'
  have hLmle : L / m ≤ L := div_le_self hL (by exact_mod_cast hm)
  set a := b + L / m with ha
  have hpt : ∀ t, ENNReal.ofReal (if b < t ∧ t ≤ b + L then min 1 (c / (t - b)) else 0) ≤
      (Ioc b a).indicator (fun _ => (1 : ENNReal)) t +
      (Ioc a (b + L)).indicator (fun t => ENNReal.ofReal (c / (t - b))) t := by
    intro t
    by_cases h : b < t ∧ t ≤ b + L
    · rw [if_pos h]
      by_cases hta : t ≤ a
      · have hmem : t ∈ Ioc b a := ⟨h.1, hta⟩
        rw [indicator_of_mem hmem]
        calc ENNReal.ofReal (min 1 (c / (t - b))) ≤ ENNReal.ofReal 1 :=
              ENNReal.ofReal_le_ofReal (min_le_left _ _)
          _ = 1 := ENNReal.ofReal_one
          _ ≤ _ := le_self_add
      · have hmem : t ∈ Ioc a (b + L) := ⟨lt_of_not_ge hta, h.2⟩
        rw [indicator_of_mem hmem]
        calc ENNReal.ofReal (min 1 (c / (t - b))) ≤ ENNReal.ofReal (c / (t - b)) :=
              ENNReal.ofReal_le_ofReal (min_le_right _ _)
          _ ≤ _ := le_add_self
    · rw [if_neg h]; simp
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_add_left (measurable_const.indicator measurableSet_Ioc)]
  rw [lintegral_indicator measurableSet_Ioc, lintegral_indicator measurableSet_Ioc]
  simp only [lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter,
    Real.volume_Ioc, one_mul]
  have hcont : ContinuousOn (fun t => c / (t - b)) (Icc a (b + L)) := by
    apply ContinuousOn.div continuousOn_const (continuousOn_id.sub continuousOn_const)
    intro x hx h0; have := hx.1; simp only [Pi.sub_apply, id] at h0; linarith
  have hint : IntegrableOn (fun t => c / (t - b)) (Ioc a (b + L)) :=
    (hcont.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  rw [← ofReal_integral_eq_lintegral_ofReal hint]
  · rw [← intervalIntegral.integral_of_le (by linarith), CALC_interval_integral b L c m hLpos hm]
    rw [← ENNReal.ofReal_add (by linarith) (mul_nonneg hc hlog)]
    apply ENNReal.ofReal_le_ofReal
    have : a - b = L / m := by rw [ha]; ring
    rw [this]
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have : 0 < t - b := by have := ht.1; linarith
    exact div_nonneg hc this.le
