-- Prove2me | solution 1 for BKMultiUnit.lemma_E_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T17:15:36.61964+00:00
-- url     : https://prove2.me/submissions/9243bcb7-3aec-483b-b723-b995ab0ec32b

import Theorems.hex_cb.hex_d8.Thm_BKMultiUnit_truncExp_beta_revenue
open BKMultiUnit MeasureTheory Set

private lemma beta_norm (n t : ℕ) (ht : 0 < t) :
    (∫ x in (0:ℝ)..1, betaDensity n t x) = 1 := by
  have pos : 0 < ∫ x in (0:ℝ)..1, x^n*(1-x)^(t-1) := by
    apply intervalIntegral.intervalIntegral_pos_of_pos_on ((by fun_prop : Continuous (fun x : ℝ => x^n*(1-x)^(t-1))).intervalIntegrable _ _) _ zero_lt_one
    intro x hx
    exact mul_pos (pow_pos hx.1 _) (pow_pos (sub_pos.mpr hx.2) _)
  simp only [betaDensity,intervalIntegral.integral_div]
  exact div_self pos.ne'

private lemma beta_pos {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) (n t : ℕ) : 0 < betaDensity n t x := by
  apply div_pos (mul_pos (pow_pos hx.1 _) (pow_pos (sub_pos.mpr hx.2) _))
  apply intervalIntegral.intervalIntegral_pos_of_pos_on ((by fun_prop : Continuous (fun x : ℝ => x^n*(1-x)^(t-1))).intervalIntegrable _ _) _ zero_lt_one
  intro y hy
  exact mul_pos (pow_pos hy.1 _) (pow_pos (sub_pos.mpr hy.2) _)

theorem solution (n t : ℕ) (hn : 1 ≤ n) (ht : 1 ≤ t) (q : ℝ) (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (fun x : ℝ => Real.log (revVCG n (n + t) (truncExp (1 / x))).toReal)
      (-1 / q + 1 / q *
        ((∫ x in q..1, -Real.log x * betaDensity n t x) /
          (Real.log q ^ 2 * (1 - (∫ x in q..1, betaDensity n t x) -
            (∫ x in q..1, -Real.log x * betaDensity n t x) / Real.log q)))) q := by
  let p := betaDensity n t
  let P (z : ℝ) := ∫ x in z..1, p x
  let h (z : ℝ) := ∫ x in z..1, -Real.log x * p x
  let F (z : ℝ) := 1 - P z - h z / Real.log z
  have hp : Continuous p := by change Continuous (fun x : ℝ => x^n*(1-x)^(t-1)/_); fun_prop
  have hlog := Real.log_neg hq.1 hq.2
  have hi : IntervalIntegrable (fun x => -Real.log x * p x) volume q 1 :=
    (intervalIntegral.intervalIntegrable_log' (a := q) (b := 1)).neg.mul_continuousOn hp.continuousOn
  have hP : HasDerivAt P (-p q) q := intervalIntegral.integral_hasDerivAt_left (hp.intervalIntegrable _ _)
    hp.stronglyMeasurable.stronglyMeasurableAtFilter hp.continuousAt
  have hh : HasDerivAt h (-(-Real.log q * p q)) q := intervalIntegral.integral_hasDerivAt_left hi
    ((Real.measurable_log.neg.mul hp.measurable).stronglyMeasurable.stronglyMeasurableAtFilter)
    ((Real.continuousAt_log hq.1.ne').neg.mul hp.continuousAt)
  have hp0 : 0 < (∫ x in (0:ℝ)..q, p x) :=
    intervalIntegral.intervalIntegral_pos_of_pos_on (hp.intervalIntegrable _ _) (fun x hx => beta_pos ⟨hx.1,hx.2.trans hq.2⟩ n t) hq.1
  have split := intervalIntegral.integral_add_adjacent_intervals (hp.intervalIntegrable (μ := volume) 0 q) (hp.intervalIntegrable q 1)
  rw [show (∫ x in (0:ℝ)..1,p x) = 1 from beta_norm n t ht] at split
  have pp : 0 < 1 - P q := by dsimp [P]; linarith
  have hnneg : 0 ≤ h q := by
    apply intervalIntegral.integral_nonneg hq.2.le
    intro x hx
    have hx' := hq.1.trans_le hx.1
    by_cases hx1 : x = 1
    · simp [hx1]
    · exact mul_nonneg (neg_nonneg.mpr (Real.log_nonpos hx'.le hx.2)) (beta_pos ⟨hx',lt_of_le_of_ne hx.2 hx1⟩ n t).le
  have hfpos : 0 < F q := sub_pos.mpr ((div_nonpos_of_nonneg_of_nonpos hnneg hlog.le).trans_lt pp)
  have hF : HasDerivAt F (h q/(q*(Real.log q)^2)) q := by
    convert! ((hP.const_sub 1).sub (hh.div (Real.hasDerivAt_log hq.1.ne') hlog.ne)) using 1
    field_simp [hq.1.ne',hlog.ne]
    ring
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hv : (fun x : ℝ => Real.log (revVCG n (n+t) (truncExp (1/x))).toReal) =ᶠ[nhds q]
      (fun x => Real.log ((n:ℝ)/x*F x)) := by
    filter_upwards [Ioo_mem_nhds hq.1 hq.2] with x hx
    exact congrArg Real.log (truncExp_beta_revenue n t hn ht x hx)
  convert! ((((hasDerivAt_const q (n:ℝ)).div (hasDerivAt_id q) hq.1.ne').mul hF).log
      (mul_pos (div_pos hn' hq.1) hfpos).ne').congr_of_eventuallyEq hv using 1
  change -1/q + 1/q*(h q/(Real.log q ^ 2*F q)) = _
  simp only [id_eq,Pi.mul_apply,Pi.div_apply]
  field_simp [hq.1.ne',hlog.ne,hfpos.ne',hn'.ne']
  ring
