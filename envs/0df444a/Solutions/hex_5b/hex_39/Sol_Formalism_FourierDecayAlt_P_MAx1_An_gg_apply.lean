-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx1.An.gg_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T08:16:10.822938+00:00
-- url     : https://prove2.me/submissions/cae996c2-c294-4a70-b3a5-e1365c326a5a

import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_8b.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerLevelsSameScalar
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx1 Formalism.FourierDecayAlt.P.MAx1.An
open Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt
open scoped ComplexConjugate
noncomputable section
variable {r : ℕ} {TT : ℝ}
namespace Formalism.FourierDecayAlt.P.MAx1.An
theorem _root_.solution (q : Qp r TT) : ((ggQ r TT : SmQ r TT) : Qp r TT → ℂ) q =
    coordE M.vz q.1 * coordE M.vzb q.1 - (TT : ℂ) := by
  first
  | rfl
  | simp [ggQ, DAlg.gg, anQ, coordQ]
end Formalism.FourierDecayAlt.P.MAx1.An
