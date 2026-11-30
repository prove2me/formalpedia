-- Prove2me | solution 1 for P2M_PI_AmpRootCommon_h__h__fb320d5d6875
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T11:52:34.305362+00:00
-- url     : https://prove2.me/submissions/c8d6793b-d316-4b36-9bbc-ac23249e1943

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
theorem _root_.solution (i : ℕ) (hi : i < 2 * r + k + 1) : hτ k r (hτ k r i) = i := by
  unfold hτ
  split_ifs <;> omega
end PI.AmpRootCommon
