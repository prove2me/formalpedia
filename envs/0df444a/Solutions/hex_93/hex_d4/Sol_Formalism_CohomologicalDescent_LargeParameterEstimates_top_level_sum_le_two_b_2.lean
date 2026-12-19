-- Prove2me | solution 2 for Formalism.CohomologicalDescent.LargeParameterEstimates.top_level_sum_le_two_b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-19T07:13:29.720687+00:00
-- url     : https://prove2.me/submissions/4b50bb62-9a2a-4856-856f-3d675106f180

import Definitions.hex_e1.hex_fc.Def_Formalism_PieriBlockIdeals_TailInequalityEventually
import Definitions.hex_c7.hex_c2.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_ParameterBounds
import Definitions.hex_21.hex_bb.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_CorollaryOfParamsSevenLinkage
import Definitions.hex_0f.hex_ad.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_LargeParameterEstimates
import Theorems.hex_65.hex_61.Thm_Formalism_CohomologicalDescent_LargeParameterEstimates_large_parameter_facts_of_hyp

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
namespace Formalism.CohomologicalDescent.LargeParameterEstimates
theorem _root_.solution {P : Par} {X' A : ℝ} (hH : P.Hyp) (hR : Rows P X' A)
    (hB : Big P.L P.x X' A) :
    P.S + P.b' * (1 + 1 / P.x + 1 / P.x ^ 2) + P.η + ((P.t : ℝ) - 1) / 2 ≤ 2 * P.b' := by
  have F := large_parameter_facts_of_hyp hH hR hB
  have hb := F.b_pos
  have hX := F.X_pos
  have hx0 : 0 < P.x := by linarith [F.x_ge]
  have hb'0 : 0 < P.b' := hH.b'_pos
  have hS0 : 0 ≤ P.S := by linarith [F.S1]
  have hSη : P.S + P.η ≤ P.b / X' := by
    rw [le_div_iff₀ hX]; linarith [hR.sum_le]
  have hB0 : 0 ≤ P.b / X' := div_nonneg hb.le hX.le
  have hb'e : P.b' = P.x * (P.b / X') := by rw [hR.b'_eq]; ring
  have h5B : 5 * (P.b / X') ≤ P.b' := by
    rw [hb'e]; nlinarith [mul_le_mul_of_nonneg_right F.x_ge hB0]
  have h1x : 1 / P.x ≤ 1 / 5 := one_div_le_one_div_of_le (by norm_num) F.x_ge
  have h1x2 : 1 / P.x ^ 2 ≤ 1 / 25 :=
    one_div_le_one_div_of_le (by norm_num) (by nlinarith [F.x_ge])
  have e1 := mul_le_mul_of_nonneg_left h1x hb'0.le
  have e2 := mul_le_mul_of_nonneg_left h1x2 hb'0.le
  have hη := F.tη
  nlinarith [e1, e2]
end Formalism.CohomologicalDescent.LargeParameterEstimates
