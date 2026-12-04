-- Prove2me | solution 1 for integratedKilledSemigroupTestLaplaceV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T13:30:14.939395+00:00
-- url     : https://prove2.me/submissions/290e3098-6b7a-4098-b983-6499f854963d

import Mathlib.MeasureTheory.Measure.GiryMonad
import Theorems.hex_ab.hex_79.Thm_Kyprianou_Ch05_killedPotential_expNeg_setLintegral
open MeasureTheory Set Filter
open scoped ENNReal
set_option autoImplicit false

theorem solution
    {E : Type} [MeasurableSpace E] (K : ℝ → Measure E)
    (hK : Measurable K) (U : Measure E)
    (hU : ∀ B : Set E, MeasurableSet B →
      U B = ∫⁻ s : ℝ in Ici 0, K s B ∂volume)
    (f : E → ENNReal) (hf : Measurable f)
    (a : ℝ) (ha : 0 ≤ a)
    (hSem : ∀ s : ℝ, 0 ≤ s →
      (∫⁻ z, f z ∂K s) = ENNReal.ofReal (Real.exp (-a*s))) :
    (∫⁻ z, f z ∂U) = (ENNReal.ofReal a)⁻¹ := by
  let V := volume.restrict (Ici (0:ℝ))
  change (∫⁻ z, f z ∂U) = _
  have he : U = V.bind K := by
    ext B hB
    rw [hU B hB,Measure.bind_apply hB hK.aemeasurable]
  rw [he,Measure.lintegral_bind hK.aemeasurable hf.aemeasurable]
  calc
    _ = ∫⁻ s : ℝ in Ici 0, ENNReal.ofReal (Real.exp (-a*s)) ∂volume := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ici] with s hs
      exact hSem s hs
    _ = _ := Kyprianou.Ch05.killedPotential_expNeg_setLintegral a ha
