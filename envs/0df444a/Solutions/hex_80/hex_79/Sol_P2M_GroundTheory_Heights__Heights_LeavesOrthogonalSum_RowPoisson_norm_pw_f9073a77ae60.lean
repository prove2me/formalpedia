-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LeavesOrthogonalSum_RowPoisson_norm_pw_f9073a77ae60
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T11:48:55.830539+00:00
-- url     : https://prove2.me/submissions/c37d42ce-c794-407e-83fd-40148d8b88c3

import Mathlib
import Definitions.hex_53.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_EisensteinTails_Statements
import Definitions.hex_d6.hex_ea.Def_GroundTheory_HeightsAndTheta_Heights_EisensteinTails_PRowPoisson
import Theorems.hex_eb.hex_f2.Thm_P2M_GroundTheory_Heights__Heights_LeavesOrthogonalSum_RowPoisson_base_pos_6b4ce51a1ddc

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
theorem _root_.solution {Y : ℝ} (hY : 0 < Y) (a : ℂ) (t : ℝ) :
    ‖pw Y a t‖ = (t ^ 2 + Y ^ 2) ^ (-a.re) := by
  rw [pw, norm_cpow_eq_rpow_re_of_pos (base_pos hY t), neg_re]
end GroundTheory.Heights₂.Heights.LeavesOrthogonalSum.RowPoisson
