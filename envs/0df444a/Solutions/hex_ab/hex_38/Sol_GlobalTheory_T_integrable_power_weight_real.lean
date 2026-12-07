-- Prove2me | solution 1 for GlobalTheory.T.integrable_power_weight_real
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T14:13:38.469304+00:00
-- url     : https://prove2.me/submissions/67b88293-55e2-436a-a145-89b22ce79772

import Mathlib
import Definitions.hex_7b.hex_95.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrablePowerWeightReal
import Mathlib
import Definitions.hex_ff.hex_95.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrablePowerWeightRealStatement
import Theorems.hex_3d.hex_18.Thm_GlobalTheory_CompanionTheory_RealTateConv_integrable_abs_rpow_mul_one_add_abs_rpow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (r N : ℝ), -1 < r → r + 1 < N → MeasureTheory.Integrable (fun x : ℝ => |x| ^ r * (1 + |x|) ^ (-N)) := by
  first | exact @GlobalTheory.CompanionTheory.RealTateConv.integrable_abs_rpow_mul_one_add_abs_rpow | exact GlobalTheory.CompanionTheory.RealTateConv.integrable_abs_rpow_mul_one_add_abs_rpow | (intros; apply GlobalTheory.CompanionTheory.RealTateConv.integrable_abs_rpow_mul_one_add_abs_rpow <;> assumption)
end _root_.GlobalTheory.T
