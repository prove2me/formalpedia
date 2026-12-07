-- Prove2me | solution 1 for DbarRegularity.norm_sub_le_of_norm_fderiv_le_on_slice
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-06T10:45:28.6035+00:00
-- url     : https://prove2.me/submissions/41268570-cdb4-4a80-bf84-d8883e124830

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Complex.Basic
import Mathlib



namespace DbarRegularity

open Metric Set Filter Topology ContinuousLinearMap

theorem norm_sub_le_of_norm_fderiv_le_on_slice_aux {X E : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (U : Set ℂ) (ρ K : ℝ) (G : ℂ × X → E)
    (hG : ∀ y ∈ U ×ˢ ball (0 : X) ρ, DifferentiableAt ℝ G y)
    (hK : ∀ y ∈ U ×ˢ ball (0 : X) ρ, ‖fderiv ℝ G y‖ ≤ K)
    {z : ℂ} (hz : z ∈ U) {x x' : X} (hx : x ∈ ball (0 : X) ρ) (hx' : x' ∈ ball (0 : X) ρ) :
    ‖G (z, x') - G (z, x)‖ ≤ K * ‖x' - x‖ := by
  have hd : ∀ y ∈ ball (0 : X) ρ, HasFDerivWithinAt (fun y => G (z, y))
      ((fderiv ℝ G (z, y)).comp (inr ℝ ℂ X)) (ball (0 : X) ρ) y := fun y hy =>
    ((hG (z, y) ⟨hz, hy⟩).hasFDerivAt.comp y (hasFDerivAt_prodMk_right z y)).hasFDerivWithinAt
  refine (convex_ball (0 : X) ρ).norm_image_sub_le_of_norm_hasFDerivWithin_le hd
    (fun y hy => ?_) hx hx'
  calc ‖(fderiv ℝ G (z, y)).comp (inr ℝ ℂ X)‖ ≤ ‖fderiv ℝ G (z, y)‖ * ‖inr ℝ ℂ X‖ :=
        opNorm_comp_le _ _
    _ ≤ K * 1 := mul_le_mul (hK (z, y) ⟨hz, hy⟩) (norm_inr_le_one ℝ ℂ X) (norm_nonneg _)
        ((norm_nonneg _).trans (hK (z, y) ⟨hz, hy⟩))
    _ = K := mul_one K

end DbarRegularity

open DbarRegularity

open Metric

theorem solution {X E : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (U : Set ℂ) (ρ K : ℝ) (G : ℂ × X → E)
    (hG : ∀ y ∈ U ×ˢ ball (0 : X) ρ, DifferentiableAt ℝ G y)
    (hK : ∀ y ∈ U ×ˢ ball (0 : X) ρ, ‖fderiv ℝ G y‖ ≤ K)
    {z : ℂ} (hz : z ∈ U) {x x' : X} (hx : x ∈ ball (0 : X) ρ) (hx' : x' ∈ ball (0 : X) ρ) :
    ‖G (z, x') - G (z, x)‖ ≤ K * ‖x' - x‖ :=
  norm_sub_le_of_norm_fderiv_le_on_slice_aux U ρ K G hG hK hz hx hx'
