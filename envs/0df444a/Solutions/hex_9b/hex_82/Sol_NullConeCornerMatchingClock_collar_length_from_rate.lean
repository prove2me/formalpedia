-- Prove2me | solution 1 for NullConeCornerMatchingClock.collar_length_from_rate
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-28T17:51:51.925756+00:00
-- url     : https://prove2.me/submissions/0578b62e-8677-4a0d-8f07-77b571608f63

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
open MeasureTheory Set
open scoped Interval

noncomputable section

namespace LocalProof

/-- With a single positive exponential clock, every radial reading before the endpoint
is bounded by the mass the remaining interval must already carry. -/
theorem logarithmic_tail {a t : ℝ} (Xi : ℝ → ℝ) (hXi : Continuous Xi)
    (hmono : MonotoneOn Xi (Icc a 1)) (hat : a ≤ t) (ht : t < 1) :
    Xi t ≤ Real.log ((∫ v in a..1, Real.exp (Xi v)) / (1 - t)) := by
  have hpos : 0 < 1 - t := sub_pos.mpr ht
  have hExp := Real.continuous_exp.comp hXi
  have htail : MonotoneOn (fun v => Real.exp (Xi v)) (Icc a 1) :=
    fun _ hx _ hy hxy => Real.exp_le_exp.mpr (hmono hx hy hxy)
  have h_lower : (1 - t) * Real.exp (Xi t) ≤ ∫ v in t..1, Real.exp (Xi v) := by
    have hconst := intervalIntegral.integral_mono_on (μ := volume) ht.le
      (continuous_const.intervalIntegrable t 1) (hExp.intervalIntegrable _ _) (fun v hv =>
        htail ⟨hat, ht.le⟩ ⟨hat.trans hv.1, hv.2⟩ hv.1)
    simpa [intervalIntegral.integral_const, smul_eq_mul] using hconst
  have h_initial : 0 ≤ ∫ v in a..t, Real.exp (Xi v) :=
    intervalIntegral.integral_nonneg hat (fun _ _ => Real.exp_nonneg _)
  have h_split := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hExp.intervalIntegrable a t) (hExp.intervalIntegrable t 1)
  simp only [Function.comp_apply] at h_split
  have hMass : (1 - t) * Real.exp (Xi t) ≤ ∫ v in a..1, Real.exp (Xi v) := by
    linarith
  have hr : Real.exp (Xi t) ≤ (∫ v in a..1, Real.exp (Xi v)) / (1-t) :=
    (le_div_iff₀ hpos).2 (by rwa [mul_comm])
  simpa using Real.log_le_log (Real.exp_pos _) hr

/-- The square-root change of variables makes the logarithmic endpoint
envelope integrable with respect to the ordinary unit-interval measure. -/
theorem average_logarithmic_envelope (q : ℝ → ℝ) (hq : Continuous q) (K : ℝ)
    (bound : ∀ r ∈ Ioo (0 : ℝ) 1, q r ≤ K - 2 * Real.log r) :
    (∫ r in (0 : ℝ)..1, q r) ≤ K + 2 := by
  have hint : IntervalIntegrable Real.log volume (0 : ℝ) 1 :=
    intervalIntegral.intervalIntegrable_log'
  have hconst : IntervalIntegrable (fun _ : ℝ => K) volume (0 : ℝ) 1 :=
    continuous_const.intervalIntegrable _ _
  have h := intervalIntegral.integral_mono_on_of_le_Ioo (by norm_num : (0 : ℝ) ≤ 1)
    (hq.intervalIntegrable 0 1) (hconst.sub (hint.const_mul 2)) bound
  rw [intervalIntegral.integral_sub hconst (hint.const_mul 2),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const,
    integral_log] at h
  simpa using h

/-- An integral-square inequality on the unit interval, with real scalar integrands. -/
theorem unit_interval_square (f : ℝ → ℝ) (hf : Continuous f) :
    (∫ r in (0 : ℝ)..1, f r) ^ 2 ≤ ∫ r in (0 : ℝ)..1, f r ^ 2 := by
  let mean := ∫ r in (0 : ℝ)..1, f r
  have hnon : 0 ≤ ∫ r in (0 : ℝ)..1, (f r - mean) ^ 2 :=
    intervalIntegral.integral_nonneg (by norm_num) (fun _ _ => sq_nonneg _)
  have heq : (fun r : ℝ => (f r - mean) ^ 2) =
      fun r => f r ^ 2 - (2 * mean) * f r + mean ^ 2 := by
    funext r
    ring
  have hp : IntervalIntegrable (fun r => f r ^ 2) volume (0 : ℝ) 1 :=
    (hf.pow 2).intervalIntegrable _ _
  have hm : IntervalIntegrable (fun r => (2 * mean) * f r) volume (0 : ℝ) 1 :=
    (hf.const_mul _).intervalIntegrable _ _
  have hc : IntervalIntegrable (fun _ : ℝ => mean ^ 2) volume (0 : ℝ) 1 :=
    continuous_const.intervalIntegrable _ _
  rw [heq, intervalIntegral.integral_add (hp.sub hm) hc,
    intervalIntegral.integral_sub hp hm, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const] at hnon
  simp only [sub_zero, one_smul] at hnon
  change mean ^ 2 ≤ ∫ r in (0 : ℝ)..1, f r ^ 2
  change 0 ≤ (∫ r in (0 : ℝ)..1, f r ^ 2) - (2 * mean) * mean + mean ^ 2 at hnon
  nlinarith

/-- The clock bounds the squared integral of the square root of focusing rate
over any terminal radial collar. The terminal focusing value can be arbitrarily large. -/
theorem clock_controls_collar (Xi rate : ℝ → ℝ)
    (hder : ∀ v, HasDerivAt Xi (rate v) v) (hRate : Continuous rate)
    {d : ℝ} (hd : 0 < d)
    (hm : MonotoneOn Xi (Icc (1 - d) 1))
    (hpos : ∀ v ∈ Icc (1 - d) 1, 0 ≤ rate v) :
    (∫ v in (1-d)..1, Real.sqrt (rate v)) ^ 2 ≤
      2 * d * (Real.log ((∫ v in (1-d)..1, Real.exp (Xi v - Xi (1-d))) / d) + 2) := by
  let b (r : ℝ) := 1 - d * r ^ 2
  let q (r : ℝ) := Xi (b r) - Xi (1-d)
  let f (r : ℝ) := r * Real.sqrt (rate (b r))
  let J := ∫ v in (1-d)..1, Real.exp (Xi v - Xi (1-d))
  have hb : Continuous b := by unfold b; fun_prop
  have hXi : Continuous Xi := continuous_iff_continuousAt.mpr fun v => (hder v).continuousAt
  have hq : Continuous q := (hXi.comp hb).sub continuous_const
  have hf : Continuous f := continuous_id.mul (Real.continuous_sqrt.comp (hRate.comp hb))
  have hb_der (r : ℝ) : HasDerivAt b (-2 * d * r) r := by
    have h : HasDerivAt b (0 - d * (2 * r ^ 1 * 1)) r :=
      (hasDerivAt_const r (1 : ℝ)).sub (((hasDerivAt_id r).pow 2).const_mul d)
    rw [show (0 : ℝ) - d * (2 * r ^ 1 * 1) = -2 * d * r by ring] at h
    exact h
  have hInterval (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) :
      b r ∈ Icc (1 - d) 1 := by
    have hsq : r ^ 2 ≤ 1 := by nlinarith [mul_nonneg hr.1 (sub_nonneg.mpr hr.2)]
    unfold b
    exact ⟨sub_le_sub_left (by simpa using mul_le_mul_of_nonneg_left hsq hd.le) _,
      sub_le_self _ (mul_nonneg hd.le (sq_nonneg r))⟩
  have hq_der (r : ℝ) : HasDerivAt q (-2 * d * r * rate (b r)) r := by
    have h : HasDerivAt q (rate (b r) * (-2 * d * r)) r :=
      ((hder (b r)).comp r (hb_der r)).sub_const (Xi (1-d))
    rwa [mul_comm (rate (b r))] at h
  have hEnvelope : ∀ r ∈ Ioo (0 : ℝ) 1, q r ≤ Real.log (J/d) - 2 * Real.log r := by
    intro r hr
    have hInterval' := hInterval r ⟨hr.1.le, hr.2.le⟩
    have hstrict : b r < 1 := by
      unfold b
      exact sub_lt_self _ (mul_pos hd (pow_pos hr.1 2))
    have hmono' : MonotoneOn (fun v => Xi v - Xi (1-d)) (Icc (1-d) 1) :=
      fun _ hx _ hy hxy => sub_le_sub_right (hm hx hy hxy) _
    have h := logarithmic_tail (fun v => Xi v - Xi (1-d))
      (hXi.sub continuous_const) hmono' hInterval'.1 hstrict
    change q r ≤ Real.log (J / (1 - b r)) at h
    have hJ : 0 < J := by
      unfold J
      apply intervalIntegral.integral_pos
      · linarith
      · exact (Real.continuous_exp.comp (hXi.sub continuous_const)).continuousOn
      · intro x _
        exact Real.exp_nonneg _
      · exact ⟨1, ⟨by linarith, le_rfl⟩, Real.exp_pos _⟩
    have hden : 1 - b r = d * r ^ 2 := by unfold b; ring
    rw [hden, Real.log_div hJ.ne' (mul_pos hd (pow_pos hr.1 2)).ne',
      Real.log_mul hd.ne' (pow_pos hr.1 2).ne', Real.log_pow] at h
    rw [Real.log_div hJ.ne' hd.ne']
    push_cast at h
    linarith
  have hMean := average_logarithmic_envelope q hq (Real.log (J/d)) hEnvelope
  have hq' : Continuous (fun r => -2 * d * r * rate (b r)) :=
    (continuous_id.const_mul _).mul (hRate.comp hb)
  have hParts := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (a := (0 : ℝ)) (b := 1) (u := id) (u' := fun _ => 1)
    (v := q) (v' := fun r => -2 * d * r * rate (b r))
    (fun r _ => hasDerivAt_id r) (fun r _ => hq_der r)
    (continuous_const.intervalIntegrable _ _) (hq'.intervalIntegrable _ _)
  have hqOne : q 1 = 0 := by simp [q, b]
  have hParts' : (∫ r in (0 : ℝ)..1, r * (-2 * d * r * rate (b r))) =
      -(∫ r in (0 : ℝ)..1, q r) := by
    simpa [hqOne] using hParts
  have hrewrite : (∫ r in (0 : ℝ)..1, r * (-2 * d * r * rate (b r))) =
      (-2*d) * (∫ r in (0 : ℝ)..1, f r ^ 2) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro r hr
    have hr' : r ∈ Icc (0 : ℝ) 1 := by simpa using hr
    have hap := hpos _ (hInterval r hr')
    simp only [f, mul_pow, Real.sq_sqrt hap]
    ring
  rw [hrewrite] at hParts'
  have hEnergy : (2*d) * (∫ r in (0 : ℝ)..1, f r ^ 2) =
      ∫ r in (0 : ℝ)..1, q r := by linarith
  have hSub := intervalIntegral.integral_comp_mul_deriv
    (a := (0 : ℝ)) (b := 1) (f := b) (f' := fun r => -2*d*r)
    (g := fun v => Real.sqrt (rate v))
    (fun r _ => hb_der r) (continuous_id.const_mul _).continuousOn
    (Real.continuous_sqrt.comp hRate)
  have hSubLeft : (∫ r in (0 : ℝ)..1, Real.sqrt (rate (b r)) * (-2*d*r)) =
      (-2*d) * (∫ r in (0 : ℝ)..1, f r) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro r _
    unfold f
    ring
  simp only [Function.comp_apply] at hSub
  rw [hSubLeft, show b 0 = 1 by simp [b], show b 1 = 1-d by simp [b],
    intervalIntegral.integral_symm (1-d) 1] at hSub
  have hInt : (∫ v in (1-d)..1, Real.sqrt (rate v)) =
      (2*d) * (∫ r in (0 : ℝ)..1, f r) := by linarith
  rw [hInt, mul_pow]
  have hSquare := unit_interval_square f hf
  calc
    (2 * d) ^ 2 * (∫ r in (0 : ℝ)..1, f r) ^ 2
      ≤ (2 * d) ^ 2 * (∫ r in (0 : ℝ)..1, f r ^ 2) :=
        mul_le_mul_of_nonneg_left hSquare (sq_nonneg _)
    _ = (2 * d) * (∫ r in (0 : ℝ)..1, q r) := by rw [← hEnergy]; ring
    _ ≤ 2 * d * (Real.log (J / d) + 2) :=
      mul_le_mul_of_nonneg_left hMean (by positivity)

/-- A nonnegative field speed with the ordered focusing rate bounds its squared
path length. This scalar statement works for both classical and vector-valued speeds. -/
theorem collar_length_from_rate (Xi rate speed : ℝ → ℝ)
    (hder : ∀ v, HasDerivAt Xi (rate v) v)
    (hRate : Continuous rate) (hSpeed : Continuous speed)
    {d : ℝ} (hd : 0 < d) (hd1 : d < 1)
    (hm : MonotoneOn Xi (Icc (1 - d) 1))
    (hpos : ∀ v ∈ Icc (1 - d) 1, 0 ≤ rate v)
    (hSpeed_nonneg : ∀ v ∈ Icc (1 - d) 1, 0 ≤ speed v)
    (hRate_bound : ∀ v ∈ Icc (1 - d) 1, v * speed v ^ 2 ≤ 4 * rate v) :
    (∫ v in (1-d)..1, speed v) ^ 2 ≤
      8 * d / (1-d) *
        (Real.log ((∫ v in (1-d)..1, Real.exp (Xi v - Xi (1-d))) / d) + 2) := by
  have hstart : 1-d ≤ 1 := by linarith
  have hroot : 0 < Real.sqrt (1-d) := Real.sqrt_pos.2 (sub_pos.mpr hd1)
  let k : ℝ := 2 / Real.sqrt (1-d)
  have hk : 0 ≤ k := by unfold k; positivity
  have hp (v : ℝ) (hv : v ∈ Icc (1-d) 1) :
      speed v ≤ k * Real.sqrt (rate v) := by
    have hprod := mul_le_mul_of_nonneg_right hv.1 (sq_nonneg (speed v))
    have hbound := hprod.trans (hRate_bound v hv)
    have hsquared : (Real.sqrt (1-d) * speed v) ^ 2 ≤
        (2 * Real.sqrt (rate v)) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (sub_nonneg.mpr hd1.le), Real.sq_sqrt (hpos v hv)]
      norm_num
      exact hbound
    have hlinear := (sq_le_sq₀ (mul_nonneg hroot.le (hSpeed_nonneg v hv))
      (mul_nonneg (by norm_num) (Real.sqrt_nonneg (rate v)))).1 hsquared
    unfold k
    rw [div_mul_eq_mul_div]
    exact (le_div_iff₀ hroot).2 (by simpa only [mul_comm (speed v)] using hlinear)
  have hIntegral := intervalIntegral.integral_mono_on (μ := volume) hstart
    (hSpeed.intervalIntegrable _ _)
    (((Real.continuous_sqrt.comp hRate).const_mul k).intervalIntegrable _ _) hp
  simp only [Function.comp_apply] at hIntegral
  rw [intervalIntegral.integral_const_mul] at hIntegral
  have hs := intervalIntegral.integral_nonneg (μ := volume) hstart hSpeed_nonneg
  have hr := intervalIntegral.integral_nonneg (μ := volume) hstart (fun v _ => Real.sqrt_nonneg (rate v))
  have hsquare := (sq_le_sq₀ hs (mul_nonneg hk hr)).2 hIntegral
  rw [mul_pow] at hsquare
  refine hsquare.trans ((mul_le_mul_of_nonneg_left
    (clock_controls_collar Xi rate hder hRate hd hm hpos) (sq_nonneg k)).trans_eq ?_)
  unfold k
  rw [div_pow, Real.sq_sqrt (sub_nonneg.mpr hd1.le)]
  ring

end LocalProof

theorem solution (Xi rate speed : ℝ → ℝ)
    (hder : ∀ v, HasDerivAt Xi (rate v) v)
    (hRate : Continuous rate) (hSpeed : Continuous speed)
    {d : ℝ} (hd : 0 < d) (hd1 : d < 1)
    (hm : MonotoneOn Xi (Icc (1 - d) 1))
    (hpos : ∀ v ∈ Icc (1 - d) 1, 0 ≤ rate v)
    (hSpeed_nonneg : ∀ v ∈ Icc (1 - d) 1, 0 ≤ speed v)
    (hRate_bound : ∀ v ∈ Icc (1 - d) 1, v * speed v ^ 2 ≤ 4 * rate v) :
    (∫ v in (1-d)..1, speed v) ^ 2 ≤
      8 * d / (1-d) *
        (Real.log ((∫ v in (1-d)..1, Real.exp (Xi v - Xi (1-d))) / d) + 2) := by
  exact LocalProof.collar_length_from_rate Xi rate speed hder hRate hSpeed hd hd1 hm hpos hSpeed_nonneg hRate_bound
