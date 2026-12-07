-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.Mx4.ioR_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:47:38.714911+00:00
-- url     : https://prove2.me/submissions/15828bd3-6c4d-4b39-b4c6-775cfb231e81

import Definitions.hex_1d.hex_9c.Def_Formalism_HermitianCurvature_StatementM
import Definitions.hex_2f.hex_1a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_EulerZetaGammaInvIdentity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt.M Formalism.FourierDecayAlt Finset
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Mx4
variable {r : ℕ}
theorem solution (P : Par) (M : Matrix (Ty P) (Ty P) ℝ) (a b : Ty P) :
    ioR P M a b = algebraMap ℂ (Pr P.r) ((M a b : ℝ) : ℂ) := by 
  rfl
