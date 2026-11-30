-- Prove2me | solution 1 for LipschitzConcentration.norm_integrable_stdGaussianPi
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:53:14.459431+00:00
-- url     : https://prove2.me/submissions/ef41bd82-cb2f-4bc8-b0c2-d692764c3497

import Definitions.hex_93.hex_04.Def_SLT_GaussianMeasure
import Definitions.hex_f8.hex_30.Def_SLT_LipschitzProperty
import Theorems.hex_43.hex_54.Thm_LipschitzConcentration_integrable_abs_eval_stdGaussianPi

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Finset BigOperators Function
open LipschitzConcentration
variable {n : ℕ}
namespace LipschitzConcentration
theorem _root_.solution :
    Integrable (fun w : Fin n → ℝ => ‖w‖) (GaussianMeasure.stdGaussianPi n) := by
  -- Use ‖w‖ ≤ Σᵢ |wᵢ| for pi-norm (sup norm)
  apply Integrable.mono (integrable_finsetSum Finset.univ (fun i _ => integrable_abs_eval_stdGaussianPi i))
  · exact continuous_norm.aestronglyMeasurable
  · filter_upwards with w
    simp only [Real.norm_eq_abs]
    have h_sum_nonneg : 0 ≤ ∑ i : Fin n, |w i| := Finset.sum_nonneg (fun i _ => abs_nonneg _)
    rw [abs_of_nonneg h_sum_nonneg, abs_of_nonneg (norm_nonneg _)]
    -- Pi norm is sup of coordinate norms: ‖w‖ = sup_i ‖w i‖
    -- We need: sup_i ‖w i‖ ≤ Σ_i |w i|
    have key : ∀ i : Fin n, ‖w i‖ ≤ ∑ j : Fin n, |w j| := fun i =>
      (Real.norm_eq_abs (w i)).symm ▸
        Finset.single_le_sum (fun j _ => abs_nonneg (w j)) (Finset.mem_univ i)
    exact pi_norm_le_iff_of_nonneg h_sum_nonneg |>.mpr key
end LipschitzConcentration
