-- Prove2me | solution 1 for RefractedLevy2010.Bridges.countableJumpLossHasZeroDerivative
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T11:08:03.751636+00:00
-- url     : https://prove2.me/submissions/c40baf2e-1f57-44d0-8669-b8c853579582

import Mathlib

open MeasureTheory Set Filter

theorem solution (J : StieltjesFunction ℝ) (S : Set ℝ)
    (hS : S.Countable) (hsupp : J.measure Sᶜ = 0) (d x : ℝ) :
    ∀ᵐ t : ℝ ∂(volume.restrict (Ioi (0 : ℝ))),
      HasDerivAt (fun t => x+d*t-J t) d t := by
  have hsing : J.measure ⟂ₘ (volume : Measure ℝ) :=
    ⟨Sᶜ, hS.measurableSet.compl, hsupp, by simpa using hS.measure_zero volume⟩
  have h : ∀ᵐ t : ℝ ∂volume, HasDerivAt (fun t => x+d*t-J t) d t := by
    filter_upwards [J.ae_hasDerivAt,hsing.rnDeriv_ae_eq_zero] with t ht hz
    have ht' : HasDerivAt J 0 t := by simpa only [hz, Pi.zero_apply, ENNReal.toReal_zero] using ht
    have hd := ((hasDerivAt_id t).const_mul d).const_add x
    change HasDerivAt ((fun y : ℝ => x+d*id y) - (J : ℝ → ℝ)) d t
    simpa only [mul_one,sub_zero] using hd.sub ht'
  exact ae_mono Measure.restrict_le_self h
