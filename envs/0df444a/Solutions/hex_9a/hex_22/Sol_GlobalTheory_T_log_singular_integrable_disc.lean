-- Prove2me | solution 1 for GlobalTheory.T.log_singular_integrable_disc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T01:37:46.440085+00:00
-- url     : https://prove2.me/submissions/4287b7e8-ae3c-4b93-bb31-e98056d9038f

import Mathlib
import Definitions.hex_8f.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogSingularIntegrableDisc
import Mathlib
import Definitions.hex_56.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ModelDdcForms
import Definitions.hex_eb.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogSingularIntegrableDiscStatement
import Theorems.hex_e3.hex_d2.Thm_GlobalTheory_PoincareDisc_lintegral_ball_lt_top


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.IndefiniteRowSideFullHecke.ModelDdcForms MeasureTheory
open scoped ContDiff
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ r : ℝ, r ≤ 1 / 2 → ∫⁻ u in Metric.ball (0 : ℂ) r, ENNReal.ofReal (1 / (‖u‖ ^ 2 * tOf u ^ 2)) < ⊤ := by
  first | exact @GlobalTheory.PoincareDisc.lintegral_ball_lt_top | exact GlobalTheory.PoincareDisc.lintegral_ball_lt_top | (intros; apply GlobalTheory.PoincareDisc.lintegral_ball_lt_top <;> assumption)
end _root_.GlobalTheory.T
