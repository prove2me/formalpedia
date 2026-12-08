-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.fubini_fixed_sign_kernel
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T12:55:19.724483+00:00
-- url     : https://prove2.me/submissions/393afcf9-3395-4453-9503-bc92f08901a9

import Mathlib.MeasureTheory.Integral.Prod

open MeasureTheory Set Filter
set_option autoImplicit false

theorem solution {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [SFinite μ] [SFinite ν]
    (K : α → β → ℝ) (H : β → ℝ)
    (hMeas : AEStronglyMeasurable (Function.uncurry K) (μ.prod ν))
    (hH : Integrable H ν)
    (hSlices : ∀ᵐ y ∂ν, Integrable (fun x => K x y) μ ∧
      ((∀ᵐ x ∂μ, 0 ≤ K x y) ∨ ∀ᵐ x ∂μ, K x y ≤ 0) ∧ (∫ x, K x y ∂μ) = H y) :
    Integrable (Function.uncurry K) (μ.prod ν) ∧
      (∫ x, (∫ y, K x y ∂ν) ∂μ) = ∫ y, H y ∂ν := by
  have hNorm : (fun y => ∫ x, ‖K x y‖ ∂μ) =ᵐ[ν] (fun y => |H y|) := by
    filter_upwards [hSlices] with y hy
    obtain ⟨hI,hS,hEq⟩ := hy
    rcases hS with hS | hS
    · have hp : 0 ≤ H y := hEq ▸ integral_nonneg_of_ae hS
      rw [abs_of_nonneg hp,← hEq]
      exact integral_congr_ae (hS.mono (fun _ hx => Real.norm_of_nonneg hx))
    · have hp : H y ≤ 0 := hEq ▸ integral_nonpos_of_ae hS
      rw [abs_of_nonpos hp,← hEq,← integral_neg]
      exact integral_congr_ae (hS.mono (fun _ hx => Real.norm_of_nonpos hx))
  have hInt : Integrable (Function.uncurry K) (μ.prod ν) :=
    (integrable_prod_iff' hMeas).2 ⟨hSlices.mono (fun _ hy => hy.1),
      hH.abs.congr hNorm.symm⟩
  refine ⟨hInt,?_⟩
  rw [integral_integral_swap hInt]
  exact integral_congr_ae (hSlices.mono (fun _ hy => hy.2.2))
