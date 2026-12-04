-- Prove2me | solution 1 for PositivityTheory.ThKR.real_smul_L2_coe
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T13:48:42.209579+00:00
-- url     : https://prove2.me/submissions/8452030e-21cc-490f-9866-d5a05fd041fb

import Mathlib
import Definitions.hex_f4.hex_2c.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLLieF
import Definitions.hex_64.hex_cb.Def_Development_WeilBound_ThetaLifts_Reductions_MetaDef
import Definitions.hex_f7.hex_f0.Def_Development_WeilBound_ThetaLifts_Reductions_RealSmulL2Coe
import Theorems.hex_43.hex_5d.Thm_Formalism_FrobeniusOrbits_Inertia_algebraMap_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Complex SchwartzMap Matrix Filter Topology Asymptotics
open scoped Real RealInnerProductSpace ContDiff
open PositivityTheory PositivityTheory.ThKR
open GlobalTheory.RealWeil PositivityTheory.RL.Up
variable {l : Type} [Fintype l]
namespace PositivityTheory.ThKR
theorem _root_.solution (t : ℝ) (v : L2 l) : (t : ℂ) • v = t • v := algebraMap_smul ℂ t v
end PositivityTheory.ThKR
