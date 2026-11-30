-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_EffectiveHS_finrank_real_euclideanSpace_complex_7675d74e400e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T11:46:22.584904+00:00
-- url     : https://prove2.me/submissions/031e5201-a6d5-4334-b8f3-4d7ebd278fe9

import Mathlib
import Definitions.hex_eb.hex_95.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_StatementsShellPolar
import Definitions.hex_fe.hex_77.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_PShellPolar

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.EffectiveHS
open MeasureTheory Set
noncomputable section
namespace GroundTheory.Heights₂.Heights.EffectiveHS
theorem _root_.solution (D : ℕ) :
    Module.finrank ℝ (EuclideanSpace ℂ (Fin D)) = 2 * D := by
  rw [← Module.finrank_mul_finrank ℝ ℂ (EuclideanSpace ℂ (Fin D)), Complex.finrank_real_complex,
    finrank_euclideanSpace_fin]
end GroundTheory.Heights₂.Heights.EffectiveHS
