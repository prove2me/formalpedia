-- Prove2me | solution 1 for Bathtub.setLIntegral_le_of_level
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T06:16:15.760924+00:00
-- url     : https://prove2.me/submissions/3e2a0251-68b2-4562-b0cf-1f2ea7be58c6

import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

open MeasureTheory Set

theorem solution {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsFiniteMeasure μ] (g : α → ENNReal) (a b : Set α) (ha : MeasurableSet a)
    (hb : MeasurableSet b) (t : ENNReal)
    (hin : ∀ᵐ x ∂μ, x ∈ a → x ∉ b → t ≤ g x)
    (hout : ∀ᵐ x ∂μ, x ∈ b → x ∉ a → g x ≤ t)
    (hmass : μ b ≤ μ a ∨ t = 0) :
    ∫⁻ x in b, g x ∂μ ≤ ∫⁻ x in a, g x ∂μ := by
  have eb := lintegral_inter_add_sdiff (μ := μ) g b ha
  have ea := lintegral_inter_add_sdiff (μ := μ) g a hb
  rw [← eb, ← ea, inter_comm b a]
  refine add_le_add le_rfl ?_
  have h1 : ∫⁻ x in b \ a, g x ∂μ ≤ ∫⁻ x in b \ a, t ∂μ := by
    apply lintegral_mono_ae
    rw [ae_restrict_iff' (hb.diff ha)]
    filter_upwards [hout] with x hx hxm
    exact hx hxm.1 hxm.2
  have h2 : ∫⁻ x in a \ b, t ∂μ ≤ ∫⁻ x in a \ b, g x ∂μ := by
    apply lintegral_mono_ae
    rw [ae_restrict_iff' (ha.diff hb)]
    filter_upwards [hin] with x hx hxm
    exact hx hxm.1 hxm.2
  rw [setLIntegral_const] at h1 h2
  refine le_trans h1 (le_trans ?_ h2)
  rcases hmass with hm | ht
  · have e1 := measure_inter_add_sdiff b ha (μ := μ)
    have e2 := measure_inter_add_sdiff a hb (μ := μ)
    rw [inter_comm b a] at e1
    rw [← e1, ← e2] at hm
    exact mul_le_mul_right ((ENNReal.add_le_add_iff_left (measure_ne_top μ _)).1 hm) t
  · simp [ht]
