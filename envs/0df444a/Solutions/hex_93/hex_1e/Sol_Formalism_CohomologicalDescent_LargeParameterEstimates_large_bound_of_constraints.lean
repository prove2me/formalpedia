-- Prove2me | solution 1 for Formalism.CohomologicalDescent.LargeParameterEstimates.large_bound_of_constraints
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T00:22:55.17394+00:00
-- url     : https://prove2.me/submissions/78284f57-5b17-4b19-9c94-be7a53b2b24f

import Definitions.hex_e1.hex_fc.Def_Formalism_PieriBlockIdeals_TailInequalityEventually
import Definitions.hex_c7.hex_c2.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_ParameterBounds
import Definitions.hex_21.hex_bb.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_CorollaryOfParamsSevenLinkage
import Definitions.hex_0f.hex_ad.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_LargeParameterEstimates
import Theorems.hex_ca.hex_91.Thm_Formalism_CohomologicalDescent_LargeParameterEstimates_forty_eight_k_sq_t_sq_lt_b
import Theorems.hex_65.hex_61.Thm_Formalism_CohomologicalDescent_LargeParameterEstimates_large_parameter_facts_of_hyp
import Theorems.hex_f1.hex_57.Thm_Formalism_CohomologicalDescent_LargeParameterEstimates_maximal_index_size_bound
import Theorems.hex_93.hex_d4.Thm_Formalism_CohomologicalDescent_LargeParameterEstimates_top_level_sum_le_two_b
import Theorems.hex_67.hex_63.Thm_Formalism_CohomologicalDescent_LargeParameterEstimates_twelve_k_t_mul_lt_b
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
open Finset
namespace Formalism.CohomologicalDescent.LargeParameterEstimates
open Classical
open Formalism.CohomologicalDescent.LogSmallConstantBounds
theorem double_length_bound_lt_width {P : Par} {X' A : ℝ} (hH : P.Hyp) (hR : Rows P X' A)
    (hB : Big P.L P.x X' A) (hw45 : P.b ^ ((4 : ℝ) / 5) ≤ P.w'' / P.S)
    (hbig : 4 * A ^ 4 * P.x ^ 2 * P.L ^ 2 < P.b ^ ((4 : ℝ) / 5)) :
    2 * (2 * P.b / P.lstar + (P.t : ℝ)) < P.w'' := by
  have F := large_parameter_facts_of_hyp hH hR hB
  have hS : 0 < P.S := by linarith [F.S1]
  have h1 : P.b ^ ((4 : ℝ) / 5) * P.S ≤ P.w'' := (le_div_iff₀ hS).1 hw45
  have h2 := mul_lt_mul_of_pos_right hbig hS
  have hK := (maximal_index_size_bound P X' A hH hR hB).2.2.2.1
  have q0 : 0 ≤ A ^ 4 * P.x ^ 2 := by positivity
  have hL2 : 1 ≤ P.L ^ 2 := by nlinarith [F.L_ge]
  have h3 := mul_nonneg q0 (mul_nonneg (sq_nonneg P.L) (sub_nonneg.2 F.S1))
  have h4 := mul_nonneg q0 (mul_nonneg hS.le (sub_nonneg.2 hL2))
  nlinarith [h1, h2, hK, h3, h4]
end Formalism.CohomologicalDescent.LargeParameterEstimates
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.LargeParameterEstimates
open Classical
open Formalism.CohomologicalDescent.LogSmallConstantBounds
theorem solution : LargeOfRows := by
  intro P X' A hH hR hB hw hbig
  exact ⟨hB.L_ge, forty_eight_k_sq_t_sq_lt_b hH hR hB, twelve_k_t_mul_lt_b hH hR hB, double_length_bound_lt_width hH hR hB hw hbig,
    top_level_sum_le_two_b hH hR hB⟩
