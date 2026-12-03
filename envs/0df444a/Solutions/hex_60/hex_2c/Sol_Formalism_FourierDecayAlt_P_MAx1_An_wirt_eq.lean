-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx1.An.wirt_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T09:02:19.988981+00:00
-- url     : https://prove2.me/submissions/b68d472e-c97f-4fd3-a7fd-dca8b3cd4c9a

import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_8b.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerLevelsSameScalar
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
import Theorems.hex_4b.hex_73.Thm_Formalism_FourierDecayAlt_P_MAx1_An_WL_apply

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
theorem _root_.solution (w : M.Var r) (F : E r → ℂ) : wirt w F = fun y => WL w (fderiv ℝ F y) := by
  funext y; rw [WL_apply]; rfl
end Formalism.FourierDecayAlt.P.MAx1.An
