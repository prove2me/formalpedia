-- Prove2me | solution 1 for Noba2018.Periodic.Bridges.resolvent_kernel_payoff_split
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T20:37:36.442807+00:00
-- url     : https://prove2.me/submissions/2fcb3439-d160-44ba-ae9d-75366b0d09a5

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic
open MeasureTheory Set
set_option autoImplicit false

theorem solution (V f : ℝ → ℝ) (θ x : ℝ) (hx : 0 ≤ x)
    (hVneg : ∀ y < 0, V y = 0)
    (hV : ContinuousOn V (Ici 0)) (hf : ContinuousOn f (Ici 0))
    (hTail : IntegrableOn (fun z : ℝ => Real.exp (-θ*z)*f z) (Ioi 0)) :
    let d (z : ℝ) := Real.exp (-θ*z)*V x - V (x-z)
    IntegrableOn (fun z => d z*f z) (Ici 0) ∧
      (∫ z in Ici (0:ℝ), d z*f z) =
        V x*(∫ z in Ioi (0:ℝ), Real.exp (-θ*z)*f z) -
        ∫ z in (0:ℝ)..x, V (x-z)*f z := by
  let d (z : ℝ) := Real.exp (-θ*z)*V x - V (x-z)
  let g (z : ℝ) := V (x-z)*f z
  let e (z : ℝ) := V x*(Real.exp (-θ*z)*f z)
  have hI : IntervalIntegrable g volume 0 x := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hx]
    exact (hV.comp (continuous_const.sub continuous_id).continuousOn
      (fun z hz => sub_nonneg.mpr hz.2)).mul (hf.mono Icc_subset_Ici_self)
  have hEq : (Ioi (0:ℝ)).indicator g = (Ioc (0:ℝ) x).indicator g := by
    funext z
    by_cases hz : 0 < z
    · by_cases h : z ≤ x
      · simp [Set.indicator,hz,h]
      · simp [g,Set.indicator,hz,h,hVneg _ (sub_neg.mpr (lt_of_not_ge h))]
    · simp [Set.indicator,hz]
  have hG : IntegrableOn g (Ioi 0) := by
    rw [← integrable_indicator_iff measurableSet_Ioi,hEq,integrable_indicator_iff measurableSet_Ioc]
    exact hI.1
  have hE : IntegrableOn e (Ioi 0) := hTail.const_mul (V x)
  have hD : IntegrableOn (fun z => d z*f z) (Ioi 0) := by
    refine (hE.sub hG).congr_fun ?_ measurableSet_Ioi
    intro z _
    dsimp [e,d,g]
    ring
  have hR : volume.restrict (Ici (0:ℝ)) = volume.restrict (Ioi 0) := by
    apply Measure.restrict_congr_set
    filter_upwards [(show ∀ᵐ (z:ℝ) ∂volume, z ≠ 0 from ae_iff.mpr (by simp))] with z hz
    exact propext ⟨fun h => lt_of_le_of_ne h (Ne.symm hz), le_of_lt⟩
  change IntegrableOn (fun z => d z*f z) (Ici 0) ∧ _
  rw [IntegrableOn,hR]
  refine ⟨hD, ?_⟩
  have hInt : (∫ z in Ioi (0:ℝ), g z) = ∫ z in (0:ℝ)..x, g z := by
    rw [intervalIntegral.integral_of_le hx,← integral_indicator measurableSet_Ioi,hEq,
      integral_indicator measurableSet_Ioc]
  rw [← hInt, ← integral_const_mul, ← integral_sub hE hG]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro z _
  dsimp [e,d,g]
  ring
