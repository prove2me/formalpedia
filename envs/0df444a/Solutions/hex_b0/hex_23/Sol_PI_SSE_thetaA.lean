-- Prove2me | solution 1 for PI.SSE.thetaA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-25T10:38:53.717842+00:00
-- url     : https://prove2.me/submissions/a998367d-37d9-46df-98c9-bbad2b22ab0d

import Mathlib
import Definitions.hex_0a.hex_2c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ThetaSeriesExistence_ThetaDerivNe
import Definitions.hex_8a.hex_08.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ThetaSeriesExistence_Development
import Definitions.hex_bb.hex_4c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ThetaSeriesExistence_ThetaA
import Theorems.hex_a1.hex_e1.Thm_PI_SSE_th_add_one
import Theorems.hex_a1.hex_b6.Thm_PI_SSE_th_add_tau
import Theorems.hex_18.hex_cb.Thm_PI_SSE_th_neg
import Theorems.hex_59.hex_bb.Thm_PI_SSE_th_diff
import Theorems.hex_65.hex_9b.Thm_PI_SSE_th_deriv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Complex
open PI PI.SSE
namespace PI.SSE
theorem _root_.solution : ThetaA := by
  intro τ hτ
  exact ⟨th_diff τ hτ, th_neg τ, th_add_one τ, th_add_tau τ, th_deriv τ hτ⟩
end PI.SSE
