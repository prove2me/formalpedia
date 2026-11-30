-- Prove2me | solution 1 for PI.PhMeasCore.UnitaryGroupMassFormula.contDiff_mulRight
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T03:27:47.457557+00:00
-- url     : https://prove2.me/submissions/d931844e-1cbe-47bb-ac08-71ff18cd71ab

import Definitions.hex_db.hex_22.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SmoothTranslationMeasure_Development
import Definitions.hex_97.hex_9d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SmoothTranslationMeasure_ContDiffMulRight
import Theorems.hex_d1.hex_89.Thm_PI_PhMeasCore_UnitaryGroupMassFormula_contDiff_matMul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped ContDiff
noncomputable section
open PI PI.PhMeasCore PI.PhMeasCore.UnitaryGroupMassFormula
open PI.PhMeasCore
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace PI.PhMeasCore.UnitaryGroupMassFormula
theorem _root_.solution {n : ℕ} (g : Matrix (Fin n) (Fin n) ℂ) :
    ContDiff ℝ ∞ (fun x : Matrix (Fin n) (Fin n) ℂ => x * g) :=
  (@contDiff_matMul n).comp (contDiff_id.prodMk contDiff_const)
end PI.PhMeasCore.UnitaryGroupMassFormula
