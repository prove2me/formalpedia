-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_ReductionToProjective_isLittleO_pow_pw_8b4358d56085
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:14:02.154865+00:00
-- url     : https://prove2.me/submissions/a431661f-ad59-4600-87ef-a679fda8923e

import Mathlib
import Definitions.hex_4f.hex_dd.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsTopPullFS
import Definitions.hex_80.hex_12.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsProjDegGenDeg
import Definitions.hex_de.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsGenDegMatAct
import Definitions.hex_12.hex_28.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsFrameChange
import Definitions.hex_be.hex_0f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsMetricToFS
import Definitions.hex_a6.hex_23.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PReductionToProjective

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.GeometryOfNumbersTheory Filter Asymptotics
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.ReductionToProjective
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.ReductionToProjective
theorem _root_.solution (D : ℕ) : (fun n : ℕ => (n : ℝ) ^ D) =o[atTop] pw D :=
  (isLittleO_pow_pow_atTop_of_lt (𝕜 := ℝ) (Nat.lt_succ_self D)).comp_tendsto tendsto_natCast_atTop_atTop
end GroundTheory.Heights₂.Heights.HilbertSamuel.ReductionToProjective
