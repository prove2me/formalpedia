-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NFx4.NO.isOpen_U
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T05:08:16.536637+00:00
-- url     : https://prove2.me/submissions/546bdfb4-ebf8-45fc-9e95-d9abc1b41f9c

import Definitions.hex_ad.hex_14.Def_Formalism_HermitianCurvature_ActualZetaSmooth
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Definitions.hex_49.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModelLevelMultiplier
import Definitions.hex_d8.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormalFormOrderZeroOfParts

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
open scoped ContDiff
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NFx4 Formalism.FourierDecayAlt.P.NFx4.NO
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
namespace Formalism.FourierDecayAlt.P.NFx4.NO
theorem _root_.solution (t : ℝ) : IsOpen {ζ : ℂ | t < Complex.normSq ζ} :=
  isOpen_lt continuous_const Complex.continuous_normSq
end Formalism.FourierDecayAlt.P.NFx4.NO
