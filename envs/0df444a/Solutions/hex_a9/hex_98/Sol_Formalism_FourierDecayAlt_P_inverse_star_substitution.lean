-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.inverse_star_substitution
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T04:12:28.509669+00:00
-- url     : https://prove2.me/submissions/7fee39a5-2eee-4c94-99b6-52558296268d

import Definitions.hex_2b.hex_65.Def_Formalism_HermitianCurvature_FiniteOrderIntersectionInSmooth
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_37.hex_20.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerParabolicCoordinates
import Theorems.hex_6f.hex_c2.Thm_Formalism_FourierDecayAlt_P_C2x2_ut_inv_super

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.FourierDecayAlt Formalism.QuantumDeterminants
open scoped ComplexConjugate
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
open C2x2
namespace Formalism.FourierDecayAlt.P
theorem _root_.solution : C2.InvStarSub := by
  intro m u hu a h
  rw [Matrix.conjTranspose_apply, ut_inv_super hu a h]
  simp
end Formalism.FourierDecayAlt.P
