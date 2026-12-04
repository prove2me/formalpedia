-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.ChartCovPf.bqL_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T01:36:56.347273+00:00
-- url     : https://prove2.me/submissions/f992a2c1-ee9b-404e-bbc6-f3ade5a23f23

import Definitions.hex_38.hex_2c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChartEqsOfParts
import Definitions.hex_30.hex_ea.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SigmaFiniteOfHaar
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_4e.hex_21.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChartCovarianceHolds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Matrix
open scoped ContDiff
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.ChartCovPf
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}
namespace Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.ChartCovPf
theorem _root_.solution (H M N : B.Mat k r) : bqL H M N = Mᴴ * H * N := rfl
end Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.ChartCovPf
