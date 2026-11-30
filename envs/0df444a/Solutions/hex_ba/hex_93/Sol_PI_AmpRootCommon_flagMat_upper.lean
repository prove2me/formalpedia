-- Prove2me | solution 1 for PI.AmpRootCommon.flagMat_upper
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T06:15:49.813885+00:00
-- url     : https://prove2.me/submissions/29869478-fe5a-43ce-8e26-71a1fb04aa5e

import Definitions.hex_2e.hex_ed.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RootMeasBig
import Definitions.hex_48.hex_f9.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RootSubgroupBasics_FlagMatLower
import Theorems.hex_bb.hex_60.Thm_PI_AmpRootCommon_flagMat_lower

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
theorem _root_.solution {z : Fin (2 * r + k + 1) → ℂ} {a : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ}
    (ha : a ∈ Nset k r) : (flagMat k r z a).BlockTriangular id := by
  intro i j hij
  have hij' : j < i := hij
  rw [flagMat_lower ha i j (le_of_lt hij'), if_neg (ne_of_gt hij')]
end PI.AmpRootCommon
