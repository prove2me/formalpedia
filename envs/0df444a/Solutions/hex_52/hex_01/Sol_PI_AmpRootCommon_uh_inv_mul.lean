-- Prove2me | solution 1 for PI.AmpRootCommon.uh_inv_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:29:14.723711+00:00
-- url     : https://prove2.me/submissions/e0d59615-ef03-4440-904c-1755dd0cf72e

import Definitions.hex_2e.hex_ed.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RootMeasBig
import Definitions.hex_48.hex_f9.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RootSubgroupBasics_FlagMatLower
import Theorems.hex_6a.hex_94.Thm_PI_AmpRootCommon_uh_left

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
noncomputable section
open PI PI.AmpRootCommon
open Formalism.QuantumDeterminants Formalism.MainNotions.S
variable {k r : ℕ}
namespace PI.AmpRootCommon
theorem _root_.solution {g : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ} (hg : g ∈ UH (Hpk k r)) :
    g⁻¹ * g = 1 := Matrix.nonsing_inv_mul g (Matrix.isUnit_det_of_left_inverse (uh_left hg))
end PI.AmpRootCommon
