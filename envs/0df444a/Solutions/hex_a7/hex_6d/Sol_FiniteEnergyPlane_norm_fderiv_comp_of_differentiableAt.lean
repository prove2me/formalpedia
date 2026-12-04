-- Prove2me | solution 1 for FiniteEnergyPlane.norm_fderiv_comp_of_differentiableAt
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-04T10:40:17.178574+00:00
-- url     : https://prove2.me/submissions/d53ed327-e621-499e-98ff-920062f3e8d3

import Mathlib.Analysis.Complex.RealDeriv



set_option autoImplicit false

namespace FiniteEnergyPlane

theorem norm_fderiv_comp_of_differentiableAt_aux {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (u : ℂ → E) (f : ℂ → ℂ) (w : ℂ) (hf : DifferentiableAt ℂ f w)
    (hu : DifferentiableAt ℝ u (f w)) :
    ‖fderiv ℝ (fun z => u (f z)) w‖ = ‖deriv f w‖ * ‖fderiv ℝ u (f w)‖ := by
  set c : ℂ := deriv f w with hc
  set M : ℂ →L[ℝ] ℂ := c • (1 : ℂ →L[ℝ] ℂ) with hMdef
  have hM : ∀ z, M z = z * c := fun z => by simp [hMdef, smul_eq_mul, mul_comm]
  have hfR : HasFDerivAt f M w := hf.hasDerivAt.complexToReal_fderiv
  have hD : fderiv ℝ (fun z => u (f z)) w = (fderiv ℝ u (f w)).comp M :=
    (hu.hasFDerivAt.comp w hfR).fderiv
  rw [hD]
  set L := fderiv ℝ u (f w)
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z => ?_
    rw [ContinuousLinearMap.comp_apply, hM]
    calc ‖L (z * c)‖ ≤ ‖L‖ * ‖z * c‖ := L.le_opNorm _
      _ = ‖c‖ * ‖L‖ * ‖z‖ := by rw [norm_mul]; ring
  · rcases eq_or_ne c 0 with h0 | h0
    · simp [h0]
    · have hcn : 0 < ‖c‖ := norm_pos_iff.2 h0
      rw [← le_div_iff₀' hcn]
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y => ?_
      have hy : L y = (L.comp M) (y / c) := by
        rw [ContinuousLinearMap.comp_apply, hM, div_mul_cancel₀ y h0]
      rw [hy]
      calc ‖(L.comp M) (y / c)‖ ≤ ‖L.comp M‖ * ‖y / c‖ := (L.comp M).le_opNorm _
        _ = ‖L.comp M‖ / ‖c‖ * ‖y‖ := by rw [norm_div]; ring

end FiniteEnergyPlane

open FiniteEnergyPlane

theorem solution {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (u : ℂ → E) (f : ℂ → ℂ) (w : ℂ) (hf : DifferentiableAt ℂ f w)
    (hu : DifferentiableAt ℝ u (f w)) :
    ‖fderiv ℝ (fun z => u (f z)) w‖ = ‖deriv f w‖ * ‖fderiv ℝ u (f w)‖ :=
  norm_fderiv_comp_of_differentiableAt_aux u f w hf hu
