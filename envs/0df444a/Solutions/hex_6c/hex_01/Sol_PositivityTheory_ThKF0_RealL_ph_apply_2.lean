-- Prove2me | solution 2 for PositivityTheory.ThKF0.RealL.ph_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T12:48:55.415868+00:00
-- url     : https://prove2.me/submissions/c6e0d463-2eb8-4e67-ac6d-14c0bb0e9393

import Definitions.hex_79.hex_7c.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_LagrangianUniqueness_RealTest
import Definitions.hex_07.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_DenseHasCompactSupport
import Definitions.hex_36.hex_8e.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_LagrangianUniqueness_HasDerivAtEc
import Theorems.hex_c2.hex_e7.Thm_PositivityTheory_ThKF0_RealL_ec_temp
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Complex MeasureTheory
open scoped Real ContDiff RealInnerProductSpace FourierTransform
noncomputable section
open PositivityTheory PositivityTheory.ThKF0 PositivityTheory.ThKF0.RealL
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
namespace PositivityTheory.ThKF0.RealL
theorem _root_.solution {q : V → ℝ} (hq : q.HasTemperateGrowth) (f : SchwartzMap V ℂ) (x : V) : ph q f x = ec (q x) * f x :=
  SchwartzMap.smulLeftCLM_apply_apply (ec_temp.comp hq) f x
end PositivityTheory.ThKF0.RealL
