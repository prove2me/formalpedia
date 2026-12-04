-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.WirtingerOperators.zop_EopZ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T02:10:09.113355+00:00
-- url     : https://prove2.me/submissions/f0d55f89-a92b-431b-b7fa-e86214fb888b

import Definitions.hex_12.hex_82.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ContDiffOfSnd
import Definitions.hex_78.hex_97.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ContDiffOnInvConjDet
import Theorems.hex_14.hex_4d.Thm_Formalism_FourierDecayAlt_P_WirtingerOperators_zop_EZ
import Theorems.hex_0d.hex_59.Thm_Formalism_FourierDecayAlt_P_WirtingerOperators_zop_EZs
import Theorems.hex_6e.hex_07.Thm_Formalism_FourierDecayAlt_P_WirtingerOperators_zop_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Topology
open scoped ComplexConjugate ContDiff
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.WirtingerOperators
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P.LevelPointCoordinates
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable (hR : ZOpRd)
include hR
namespace Formalism.FourierDecayAlt.P.WirtingerOperators
theorem _root_.solution (k r j : ℕ) (p q : Fin (2 * r + k + 1)) : ZOp (E := E) (EopZ k r j p q) := by
  unfold EopZ
  split_ifs
  · exact zop_EZ hR _ _
  · exact zop_zero
  · exact zop_EZs hR _ _
  · exact zop_zero
  · exact zop_zero
end Formalism.FourierDecayAlt.P.WirtingerOperators
