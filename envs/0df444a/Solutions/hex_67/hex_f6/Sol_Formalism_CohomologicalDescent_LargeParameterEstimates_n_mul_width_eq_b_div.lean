-- Prove2me | solution 1 for Formalism.CohomologicalDescent.LargeParameterEstimates.n_mul_width_eq_b_div
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:51:05.230105+00:00
-- url     : https://prove2.me/submissions/431935d9-d689-4c0d-b356-ff0254e5a55c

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
theorem solution {P : Par} {X' A : ℝ} (hH : P.Hyp) (hR : Rows P X' A) (hB : Big P.L P.x X' A) :
    (P.n : ℝ) * P.w'' = P.b / X' := by
  have F := large_parameter_facts_of_hyp hH hR hB
  have hx : (0 : ℝ) < P.x := by linarith [F.x_ge]
  have hn : (0 : ℝ) < P.n := by linarith [F.n1]
  have hX := F.X_pos
  unfold Par.w''
  rw [hR.b'_eq]
  field_simp
  try ring
