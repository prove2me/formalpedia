-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.continuousGeometricRenewalDensityV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T12:41:14.968791+00:00
-- url     : https://prove2.me/submissions/0f1b03a3-e707-4d6b-8dff-a16c6967f640

import Theorems.hex_65.hex_31.Thm_Kyprianou_Ch08_StageB_weightedGeometricDensityBoundV1
import Theorems.hex_00.hex_52.Thm_Kyprianou_Ch08_StageB_nonnegativeCausalSeriesPointwiseRenewalV1
import Theorems.hex_84.hex_ff.Thm_AvramDividend_Classical_causal_subunit_shifted_renewal_density_continuous_integrable_at_zero
import Theorems.hex_c1.hex_2a.Thm_AvramDividend_Classical_causal_subunit_any_real_recursion_power_bounds
import Theorems.hex_5a.hex_f3.Thm_AvramDividend_Classical_causal_full_convolution_powers_zero_nonpositive
import Theorems.hex_ea.hex_71.Thm_AvramDividend_Classical_causal_subunit_full_convolution_pointwise_integrable
import Theorems.hex_66.hex_7e.Thm_AvramDividend_Classical_causal_subunit_shifted_renewal_series_summable
import Theorems.hex_70.hex_ab.Thm_AvramDividend_Classical_nonnegative_real_causal_convolution_powers_density_identification
import Theorems.hex_1e.hex_4f.Thm_AvramDividend_Classical_renewal_measure_positive_interval_cumulative_eq_series_integral
import Theorems.hex_45.hex_56.Thm_AvramDividend_Classical_contDiffOn_one_const_add_intervalIntegral
import Theorems.hex_f4.hex_d3.Thm_AvramDividend_Classical_causal_subunit_renewal_density_l1_resolvent_for_any_recursion
import Theorems.hex_7c.hex_57.Thm_AvramDividend_Classical_causal_renewal_shifted_tsum_eq_unshifted
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open AvramDividend.Classical MeasureTheory Set
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000

theorem solution
    (κ W : ℝ → ℝ) (ρ c : ℝ)
    (hρpos : 0 < ρ) (hρlt : ρ < 1)
    (hcont : ContinuousOn κ (Ioi (0 : ℝ)))
    (hκmeas : Measurable κ)
    (hanti : AntitoneOn κ (Ioi (0 : ℝ)))
    (hkzero : ∀ t : ℝ, t ≤ 0 → κ t = 0)
    (hkpos : ∀ t : ℝ, 0 ≤ κ t)
    (hkL1 : IntegrableOn κ (Ioi (0 : ℝ)) volume)
    (hmass : (∫ t in Ioi (0 : ℝ), κ t) = ρ)
    (M : ℕ → Measure ℝ)
    (hM0 : M 0 = Measure.dirac (0 : ℝ))
    (hMrec : ∀ n : ℕ, M (n + 1) =
      (volume.withDensity (fun x : ℝ => ENNReal.ofReal (κ x))).conv (M n))
    (hW : ∀ x : ℝ, 0 < x →
      W x - W 0 = c * ((Measure.sum M) (Ioc (0 : ℝ) x)).toReal) :
    ∃ R : ℝ → ℝ, Measurable R ∧ Integrable R volume ∧
      ContinuousOn R (Ioi 0) ∧ (∀ x, 0 ≤ R x) ∧
      (∀ x, x ≤ 0 → R x = 0) ∧
      (∫ x, R x) = ρ/(1-ρ) ∧
      (∃ B : ℝ, 0 ≤ B ∧ ∀ x : ℝ, ‖x * R x‖ ≤ B) ∧
      (∀ x : ℝ, R x = κ x + ∫ y : ℝ, κ y * R (x-y)) ∧
      (∀ x > 0, W x = W 0 + c * ∫ y in (0 : ℝ)..x, R y) := by
  obtain ⟨F, hF0, hFrec, hRcont, hRint⟩ :=
    causal_subunit_shifted_renewal_density_continuous_integrable_at_zero
      κ ρ 1 hρpos hρlt hcont hanti hkzero (fun x _ => hkpos x) hkL1 hmass
  obtain ⟨_hint, _hFint, hFpos', hFbound⟩ := causal_subunit_any_real_recursion_power_bounds
      κ ρ F hρpos hρlt hcont hanti hkzero (fun x _ => hkpos x) hkL1 hmass hF0 hFrec
  have hFz := causal_full_convolution_powers_zero_nonpositive κ F hkzero hF0 hFrec
  have hFpos (n : ℕ) (x : ℝ) : 0 ≤ F n x := by
    rcases le_total 0 x with hp | hn
    · exact hFpos' n x hp
    · rw [hFz n x hn]
  have hFm (n : ℕ) : Measurable (F n) := by
    induction n with
    | zero => simpa [hF0] using hκmeas
    | succ n ih =>
      rw [hFrec n]
      have hm : Measurable (fun p : ℝ × ℝ => κ p.2 * F n (p.1 - p.2)) :=
        (hκmeas.comp measurable_snd).mul (ih.comp (measurable_fst.sub measurable_snd))
      exact (hm.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure ℝ))).measurable
  have hintP := causal_subunit_full_convolution_pointwise_integrable κ ρ F
      hρpos hρlt hcont hanti hkzero (fun x _ => hkpos x) hkL1 hmass hF0 hFrec
  have hFs := causal_subunit_shifted_renewal_series_summable κ F ρ hρpos hρlt
      hkzero hF0 hFrec hFpos' hFbound
  have hSucc : ∀ n : ℕ, M (n + 1) = volume.withDensity (fun x : ℝ => ENNReal.ofReal (F n x)) := by
    have hbase : M (0 + 1) = volume.withDensity (fun x : ℝ => ENNReal.ofReal (κ x)) := by
      rw [hMrec 0, hM0, Measure.conv_dirac_zero]
    exact nonnegative_real_causal_convolution_powers_density_identification κ F
      (fun n => M (n+1)) hkpos hFpos hκmeas hFm hintP hF0 hFrec hbase
      (fun n => by simpa only [Nat.add_assoc] using hMrec (n+1))

  let R := fun x : ℝ => ∑' n : ℕ, F n x
  have hQ (x : ℝ) : Summable (fun n => F n x) := by
    by_cases hx : 0 < x
    · have hgeom := summable_pow_mul_geometric_of_norm_lt_one 2 (r := ρ)
        (by simpa [Real.norm_eq_abs, abs_of_pos hρpos] using hρlt)
      have hb : Summable (fun n : ℕ => (((n+1 : ℕ) : ℝ)^2 * ρ^(n+1))/x) :=
        ((summable_nat_add_iff 1).2 hgeom).div_const x
      exact Summable.of_nonneg_of_le (fun n => hFpos n x) (fun n => by simpa using hFbound n x hx) hb
    · simp [hFz _ x (le_of_not_gt hx)]
  have hRsh (x : ℝ) : (∑' n : ℕ, if n = 0 then (0 : ℝ) else F (n - 1) x) = R x :=
    causal_renewal_shifted_tsum_eq_unshifted _ (hQ x)
  have hmR : Measurable R := Measurable.tsum hFm
  have hR0 (x : ℝ) : 0 ≤ R x := tsum_nonneg (fun n => hFpos n x)
  have hRz (x : ℝ) (hx : x ≤ 0) : R x = 0 := by simp [R, hFz _ x hx]
  have hRc : ContinuousOn R (Ioi 0) := hRcont.congr (fun x _ => (hRsh x).symm)
  have hPart := causal_subunit_renewal_density_l1_resolvent_for_any_recursion
    κ ρ hρpos hρlt hcont hanti hkzero (fun x _ => hkpos x) hkL1 hmass F hF0 hFrec
  have hRs : (Ioi (0 : ℝ)).indicator R = R := by
    funext x
    by_cases hx : x ∈ Ioi (0 : ℝ)
    · exact indicator_of_mem hx _
    · rw [indicator_of_notMem hx]
      exact (hRz x (not_lt.mp hx)).symm
  have hRi : Integrable R volume := by
    rw [← hRs]
    exact integrable_indicator_iff measurableSet_Ioi |>.2 hPart.1
  have hRM : (∫ x, R x) = ρ/(1-ρ) := by
    rw [← hRs, integral_indicator measurableSet_Ioi]
    exact hPart.2
  obtain ⟨B, hB, hBound⟩ := Kyprianou.Ch08.StageB.weightedGeometricDensityBoundV1 R F ρ
    hρpos.le hρlt hRz (fun n x _ => hFpos n x)
    (fun n x hx => by simpa using hFbound n x hx) (fun _ _ => rfl)
  have hBound' (x : ℝ) : ‖x * R x‖ ≤ B := by
    simpa only [Real.norm_eq_abs] using hBound x
  have hRRec : ∀ x : ℝ, R x = κ x + ∫ y : ℝ, κ y * R (x-y) :=
    Kyprianou.Ch08.StageB.nonnegativeCausalSeriesPointwiseRenewalV1 κ F hkpos hFpos hF0
      (fun n x => congrFun (hFrec n) x) hintP hQ
  refine ⟨R, hmR, hRi, hRc, hR0, hRz, hRM, ⟨B, hB, hBound'⟩, hRRec, ?_⟩
  · intro x hx
    have hInt (x : ℝ) (hx : 0 < x) :
        IntervalIntegrable (fun t => ∑' n : ℕ, if n = 0 then (0 : ℝ) else F (n - 1) t) volume 0 x := by
      simpa only [one_mul] using hRint x hx
    have heq := renewal_measure_positive_interval_cumulative_eq_series_integral F M
      hFpos hFm hFs hM0 hSucc x hx.le (hInt x hx)
    simp_rw [hRsh] at heq
    have hW' := hW x hx
    rw [heq] at hW'
    linarith
