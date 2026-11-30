-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_FlagBundles_BarCurve_continuous_normSqSum_one_a8ad29ccd87a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T19:53:17.99983+00:00
-- url     : https://prove2.me/submissions/71b9121e-2b3c-4836-b1ff-e2074fafe68a

import Mathlib
import Definitions.hex_e4.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_Statements
import Definitions.hex_4b.hex_82.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_PBarCurveForm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.FlagBundles
open scoped ComplexConjugate Topology
open GroundTheory.Heights₂.Heights
noncomputable section
open GroundTheory.Heights₂.Heights.FlagBundles.BarCurve
namespace GroundTheory.Heights₂.Heights.FlagBundles.BarCurve
theorem _root_.solution : Continuous (normSqSum : (Fin 1 → ℂ) → ℝ) := by
  unfold normSqSum; fun_prop
end GroundTheory.Heights₂.Heights.FlagBundles.BarCurve
