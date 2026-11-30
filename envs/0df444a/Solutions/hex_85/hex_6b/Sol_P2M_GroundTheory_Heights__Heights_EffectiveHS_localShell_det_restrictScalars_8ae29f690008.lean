-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_EffectiveHS_localShell_det_restrictScalars_8ae29f690008
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T11:58:03.445146+00:00
-- url     : https://prove2.me/submissions/911802c9-1138-4c1e-bc31-7a6f5f2671ae

import Mathlib
import Definitions.hex_23.hex_71.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_StatementsLocalShell
import Definitions.hex_eb.hex_95.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_StatementsShellPolar
import Definitions.hex_77.hex_54.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_PLocalShell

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
open MeasureTheory Set Filter Topology
noncomputable section
namespace GroundTheory.Heights₂.Heights.EffectiveHS
theorem _root_.solution {D : ℕ} (A : (Fin D → ℂ) →L[ℂ] (Fin D → ℂ)) :
    |(A.restrictScalars ℝ).det| = ‖LinearMap.det (A : (Fin D → ℂ) →ₗ[ℂ] (Fin D → ℂ))‖ ^ 2 := by
  have : (A.restrictScalars ℝ).det =
      Complex.normSq (LinearMap.det (A : (Fin D → ℂ) →ₗ[ℂ] (Fin D → ℂ))) := by
    rw [ContinuousLinearMap.det, ContinuousLinearMap.coe_restrictScalars,
      LinearMap.det_restrictScalars, Algebra.norm_complex_apply]
  rw [this, Complex.normSq_eq_norm_sq, abs_of_nonneg (by positivity)]
end GroundTheory.Heights₂.Heights.EffectiveHS
