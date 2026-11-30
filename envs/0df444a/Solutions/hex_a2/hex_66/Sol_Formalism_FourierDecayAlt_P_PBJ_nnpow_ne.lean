-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBJ.nnpow_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T09:19:54.079504+00:00
-- url     : https://prove2.me/submissions/84f69fe0-db43-43c1-9f7a-d2c525864144

import Definitions.hex_fb.hex_91.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FubiniHeadLastPart
import Definitions.hex_4a.hex_b9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StabilizerBlockPoint
import Definitions.hex_d3.hex_97.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ContinuousInvUpper
import Definitions.hex_34.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SymmetricScalarBlockMatrixOneZero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Formalism.FourierDecayAlt
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBJ
open Formalism.FourierDecayAlt.P.PBJ.Om
namespace Formalism.FourierDecayAlt.P.PBJ
theorem _root_.solution (β : ℂ) (hβ : β ≠ 0) (N : ℕ) :
    (((Real.toNNReal (‖β‖ / (2 * Real.pi)) ^ N : NNReal) : ℝ) : ℂ) ≠ 0 := by
  have hc : 0 < ‖β‖ / (2 * Real.pi) := div_pos (norm_pos_iff.2 hβ) (by positivity)
  rw [Ne, Complex.ofReal_eq_zero, NNReal.coe_eq_zero]
  exact pow_ne_zero _ (ne_of_gt (Real.toNNReal_pos.2 hc))
end Formalism.FourierDecayAlt.P.PBJ
