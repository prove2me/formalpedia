-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LeavesOrthogonalSum_RowPoisson_continuous_pw_b2f28963a69a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T11:44:57.300645+00:00
-- url     : https://prove2.me/submissions/9ecd918b-cf0c-4a8f-ae33-1c737ed15cf5

import Mathlib
import Definitions.hex_53.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_EisensteinTails_Statements
import Definitions.hex_d6.hex_ea.Def_GroundTheory_HeightsAndTheta_Heights_EisensteinTails_PRowPoisson
import Theorems.hex_60.hex_ec.Thm_P2M_GroundTheory_Heights__Heights_LeavesOrthogonalSum_RowPoisson_hasDerivAt_pw_63244d473c9a

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LeavesOrthogonalSum
open Complex MeasureTheory Filter Asymptotics
open scoped Real FourierTransform
noncomputable section
open GroundTheory.Heights₂.Heights.LeavesOrthogonalSum.RowPoisson
namespace GroundTheory.Heights₂.Heights.LeavesOrthogonalSum.RowPoisson
theorem _root_.solution {Y : ℝ} (hY : 0 < Y) (a : ℂ) : Continuous (pw Y a) :=
  continuous_iff_continuousAt.2 fun t ↦ (hasDerivAt_pw hY a t).continuousAt
end GroundTheory.Heights₂.Heights.LeavesOrthogonalSum.RowPoisson
