-- Prove2me | solution 1 for Noba2021.Bridges.nNRealPoissonRectangleIntensity
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T18:26:53.88847+00:00
-- url     : https://prove2.me/submissions/b9dbba82-b92c-482f-aaf5-9a19ba037b34

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution (ν : Measure ℝ) [IsFiniteMeasure ν] (s t : ℝ≥0)
    (B : Set ℝ) (hB : MeasurableSet B) :
    let τ := Measure.map Real.toNNReal (volume.restrict (Ici (0:ℝ)))
    (τ.prod ν) (Ioc s t ×ˢ B) = (↑(t-s) : ℝ≥0∞)*ν B := by
  dsimp only
  rw [Measure.prod_prod,Measure.map_apply measurable_real_toNNReal measurableSet_Ioc]
  have hSet : Real.toNNReal ⁻¹' Ioc s t ∩ Ici (0:ℝ) = Ioc (s:ℝ) (t:ℝ) := by
    ext x
    constructor
    · rintro ⟨⟨hs,ht⟩,hx⟩
      change 0≤x at hx
      have Hs : (s:ℝ)<(Real.toNNReal x:ℝ) := by exact_mod_cast hs
      have Ht : (Real.toNNReal x:ℝ)≤t := by exact_mod_cast ht
      change (s:ℝ)<x ∧ x≤(t:ℝ)
      simpa only [Real.coe_toNNReal x hx] using And.intro Hs Ht
    · rintro ⟨hs,ht⟩
      have hx : 0≤x := s.coe_nonneg.trans hs.le
      exact ⟨⟨by exact_mod_cast (show (s:ℝ)<(Real.toNNReal x:ℝ) by simpa [Real.coe_toNNReal x hx] using hs),
        by exact_mod_cast (show (Real.toNNReal x:ℝ)≤t by simpa [Real.coe_toNNReal x hx] using ht)⟩,hx⟩
  rw [Measure.restrict_apply (measurable_real_toNNReal measurableSet_Ioc),hSet,Real.volume_Ioc]
  by_cases h : s≤t
  · rw [← NNReal.coe_sub h, ENNReal.ofReal_coe_nnreal]
  · rw [tsub_eq_zero_of_le (le_of_not_ge h),ENNReal.coe_zero,zero_mul,
      ENNReal.ofReal_eq_zero.mpr (sub_nonpos.mpr (by exact_mod_cast le_of_not_ge h)),zero_mul]
