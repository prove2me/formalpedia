-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.GermFibreKernels.lam_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T03:32:43.226244+00:00
-- url     : https://prove2.me/submissions/3c03912f-4bb8-4275-99b9-d72723943c0e

import Definitions.hex_54.hex_af.Def_Formalism_HermitianCurvature_StatementU
import Definitions.hex_ec.hex_52.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PsiNegBetaL
import Definitions.hex_1c.hex_e7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ToStdAppend

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.GermFibreKernels
open Formalism.FourierDecayAlt NumberField
noncomputable section
namespace Formalism.FourierDecayAlt.P.GermFibreKernels
theorem _root_.solution (g : ℝ) (hg : 0 < g) (n : ℤ) : 0 < (g / (2 * Real.pi)) ^ n := by positivity
end Formalism.FourierDecayAlt.P.GermFibreKernels
