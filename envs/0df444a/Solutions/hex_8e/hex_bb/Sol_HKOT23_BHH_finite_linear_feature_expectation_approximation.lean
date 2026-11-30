-- Prove2me | solution 1 for HKOT23.BHH.finite_linear_feature_expectation_approximation
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-11-29T23:11:52.331735+00:00
-- url     : https://prove2.me/submissions/4edfc156-86c8-4050-ab3d-0b90763b4d97

import Mathlib
import Theorems.hex_c0.hex_f2.Thm_HKOT23_BHH_finite_feature_expectation_approximation
set_option autoImplicit false
open MeasureTheory
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH

theorem solution {Ω E F : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (f : Ω → E) (hf : Integrable f μ)
    (L : E →L[ℝ] F) (eps : ℝ) (heps : 0 < eps) :
    ∃ N : ℕ, 0 < N ∧ N ≤ Module.finrank ℝ E+1 ∧
      ∃ points : Fin N → Ω, ∃ w : Fin N → ℝ,
        (∀ i, 0 ≤ w i) ∧ (∑ i, w i=1) ∧
          ‖(∑ i, w i • L (f (points i)))-(∫ x, L (f x) ∂μ)‖ < eps := by
  have hden : 0 < ‖L‖+1 := by positivity
  obtain ⟨N,hN,hcard,points,w,hw,hsum,herr⟩ :=
    HKOT23.BHH.finite_feature_expectation_approximation μ f hf (eps/(‖L‖+1)) (div_pos heps hden)
  refine ⟨N,hN,hcard,points,w,hw,hsum,?_⟩
  have he : (∑ i, w i • L (f (points i)))-(∫ x, L (f x) ∂μ)=
      L ((∑ i, w i • f (points i))-(∫ x, f x ∂μ)) := by
    rw [map_sub,map_sum]
    simp_rw [map_smul]
    rw [L.integral_comp_comm hf]
  rw [he]
  have hnorm := L.le_opNorm ((∑ i, w i • f (points i))-(∫ x, f x ∂μ))
  calc
    _ ≤ (‖L‖+1)*‖(∑ i, w i • f (points i))-(∫ x, f x ∂μ)‖ :=
      hnorm.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
    _ < (‖L‖+1)*(eps/(‖L‖+1)) := mul_lt_mul_of_pos_left herr hden
    _ = eps := mul_div_cancel₀ eps (ne_of_gt hden)
