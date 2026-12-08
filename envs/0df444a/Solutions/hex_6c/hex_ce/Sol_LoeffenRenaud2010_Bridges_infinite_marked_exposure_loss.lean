-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.infinite_marked_exposure_loss
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-08T15:12:46.626618+00:00
-- url     : https://prove2.me/submissions/2f2d2ff9-e158-4303-af6f-ed559e7cbc9c

import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

open MeasureTheory Set
open scoped ENNReal
set_option autoImplicit false

theorem solution {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    (μ : Measure α) (ν : Measure β) [SFinite ν] (P : Measure γ)
    (f : α → ℝ≥0∞) (g : β → ℝ≥0∞) (loss L : γ → ℝ≥0∞)
    (hf : AEMeasurable f μ) (hg : AEMeasurable g ν)
    (hpos : 0 < ∫⁻ a, f a ∂μ) (hinf : (∫⁻ b, g b ∂ν)=⊤)
    (hcomp : (∫⁻ w, L w ∂P) = ∫⁻ p, f p.1*g p.2 ∂(μ.prod ν))
    (hbound : L ≤ᵐ[P] loss) :
    (∫⁻ w, loss w ∂P)=⊤ := by
  have h1 : (∫⁻ w, L w ∂P) = ⊤ := by
    rw [hcomp, lintegral_prod_mul hf hg, hinf, ENNReal.mul_top hpos.ne']
  apply top_unique
  rw [← h1]
  exact lintegral_mono_ae hbound

