-- Prove2me | solution 1 for P2M_PI_AmpRootCommon_hs_h__f98516a764ef
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:03:09.973161+00:00
-- url     : https://prove2.me/submissions/a121528c-d800-4a46-b4b5-a80f217f6d59

import Definitions.hex_2e.hex_ed.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RootMeasBig
import Definitions.hex_48.hex_f9.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RootSubgroupBasics_FlagMatLower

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
theorem _root_.solution (i : ℕ) (hi : i < 2 * r + k + 1) : hs k r (hτ k r i) = hs k r i := by
  unfold hs hτ
  split_ifs <;> first | rfl | (exfalso; omega)
end PI.AmpRootCommon
