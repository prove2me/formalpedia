-- Prove2me | solution 1 for ZORiem.RSGD.corollary_2_1
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-03T20:46:42.738237+00:00
-- url     : https://prove2.me/submissions/2b8ad39c-bcb8-4f3f-ba19-dab9c1aaa648

import Mathlib
import Theorems.hex_b3.hex_bc.Thm_RandomGradFree_Smooth_gaussian_moment_bound

open MeasureTheory ProbabilityTheory

theorem solution {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (X : Submodule ℝ E) (d : ℕ) (hX : Module.finrank ℝ X = d) (p : ℝ) (hp : 2 ≤ p) :
    Integrable (fun u₀ : E => ‖X.starProjection u₀‖ ^ p) (stdGaussian E) ∧
    ∫ u₀, ‖X.starProjection u₀‖ ^ p ∂(stdGaussian E) ≤ ((d : ℝ) + p) ^ (p / 2) := by
  let _ : MeasurableSpace X := borel X
  have _ : BorelSpace X := ⟨rfl⟩
  have hp0 : 0 ≤ p := by linarith
  set P : E →L[ℝ] X := X.orthogonalProjectionOnto
  have hPm : Measurable P := P.continuous.measurable
  have hnorm : ∀ u, ‖X.starProjection u‖ = ‖P u‖ := fun u => by
    rfl
  -- the image of the standard Gaussian under the projection is the standard Gaussian of `X`
  have hmap : (stdGaussian E).map P = stdGaussian X := by
    apply Measure.ext_of_charFunDual
    ext L
    have hLP : ‖L.comp P‖ = ‖L‖ := by
      apply le_antisymm
      · calc ‖L.comp P‖ ≤ ‖L‖ * ‖P‖ := L.opNorm_comp_le P
          _ ≤ ‖L‖ * 1 := by gcongr; exact X.orthogonalProjectionOnto_norm_le
          _ = ‖L‖ := mul_one _
      · have hL : L = (L.comp P).comp X.subtypeL := by
          ext x; simp [P]
        calc ‖L‖ = ‖(L.comp P).comp X.subtypeL‖ := by rw [← hL]
          _ ≤ ‖L.comp P‖ * ‖X.subtypeL‖ := ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ ‖L.comp P‖ * 1 := by gcongr; exact X.norm_subtypeL_le
          _ = ‖L.comp P‖ := mul_one _
    rw [charFunDual_map, charFunDual_stdGaussian, charFunDual_stdGaussian, hLP]
  have hint_X : Integrable (fun v : X => ‖v‖ ^ p) (stdGaussian X) := by
    have h := IsGaussian.memLp_id (stdGaussian X) (ENNReal.ofReal p) ENNReal.ofReal_ne_top
    have := h.integrable_norm_rpow (by simp; linarith) ENNReal.ofReal_ne_top
    simpa [ENNReal.toReal_ofReal hp0] using this
  have heq : (fun u₀ : E => ‖X.starProjection u₀‖ ^ p) = (fun v : X => ‖v‖ ^ p) ∘ P := by
    funext u; simp [hnorm]
  refine ⟨?_, ?_⟩
  · rw [heq]
    rw [← hmap] at hint_X
    exact hint_X.comp_measurable hPm
  · have h1 : ∫ u₀, ‖X.starProjection u₀‖ ^ p ∂(stdGaussian E) = RandomGradFree.Shared.moment X p := by
      rw [RandomGradFree.Shared.moment, ← hmap, integral_map hPm.aemeasurable
        (by fun_prop)]
      simp [hnorm]
    rw [h1]
    have := ((RandomGradFree.Smooth.gaussian_moment_bound X p).2 hp).2
    rw [hX] at this
    simpa [add_comm] using this
