-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.JFxE.cVRight
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-25T07:44:25.24589+00:00
-- url     : https://prove2.me/submissions/d6ca3cbf-5c69-4ae2-95b4-68f80030aacc

import Definitions.hex_aa.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_EHcChange
import Definitions.hex_32.hex_80.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DilationUnipotentWeylMeasure
import Definitions.hex_0c.hex_44.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CapAdInv
import Theorems.hex_5d.hex_c5.Thm_Formalism_FourierDecayAlt_P_JFxE_capAdInv
import Theorems.hex_85.hex_70.Thm_Formalism_FourierDecayAlt_P_JFxB_cvRight_of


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
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.JFxE
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.P.BetaSesquilinearity Formalism.FourierDecayAlt.P.JFxB
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
namespace Formalism.FourierDecayAlt.P.JFxE
theorem _root_.solution : JF.CVRight := cvRight_of capAdInv
end Formalism.FourierDecayAlt.P.JFxE
