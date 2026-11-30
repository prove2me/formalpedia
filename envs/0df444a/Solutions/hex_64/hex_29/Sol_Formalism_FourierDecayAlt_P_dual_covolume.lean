-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.dual_covolume
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-25T16:48:30.215777+00:00
-- url     : https://prove2.me/submissions/cdea10d5-2861-4959-aa9b-1df157476a32

import Definitions.hex_c7.hex_19.Def_Formalism_HermitianCurvature_StatementJ
import Definitions.hex_9a.hex_f2.Def_Lemmata_FiberEquations_FiberEq
import Definitions.hex_97.hex_b2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DualCovolumeChangeOfVariables
import Theorems.hex_be.hex_f0.Thm_Formalism_FourierDecayAlt_P_Jx3_t_DualCovolume

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset NumberField Formalism.FourierDecayAlt Formalism.FourierDecayAlt.J Module
open scoped ComplexConjugate nonZeroDivisors
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
namespace Formalism.FourierDecayAlt.P
theorem _root_.solution : Formalism.FourierDecayAlt.J.DualCovolume := Jx3.t_DualCovolume
end Formalism.FourierDecayAlt.P
