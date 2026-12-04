-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.WirtingerOperators.zop_Aform
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T04:34:11.79373+00:00
-- url     : https://prove2.me/submissions/f75d8ffc-41dd-45be-9fcb-66204784f094

import Definitions.hex_12.hex_82.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ContDiffOfSnd
import Definitions.hex_78.hex_97.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ContDiffOnInvConjDet
import Theorems.hex_99.hex_69.Thm_Formalism_FourierDecayAlt_P_WirtingerOperators_contDiffOn_invDet
import Theorems.hex_0e.hex_a9.Thm_Formalism_FourierDecayAlt_P_WirtingerOperators_contDiffOn_invConjDet
import Theorems.hex_55.hex_13.Thm_Formalism_FourierDecayAlt_P_WirtingerOperators_zop_AZ
import Theorems.hex_70.hex_61.Thm_Formalism_FourierDecayAlt_P_WirtingerOperators_zop_AvZ
import Theorems.hex_e1.hex_f4.Thm_Formalism_FourierDecayAlt_P_WirtingerOperators_ZOp_cmul
import Theorems.hex_6e.hex_07.Thm_Formalism_FourierDecayAlt_P_WirtingerOperators_zop_zero
import Theorems.hex_df.hex_87.Thm_PI_UnitaryGroupMassFormula_QmBorderFull_cmul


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
theorem _root_.solution (k r j : ℕ) (hj : j + 1 ≤ r) (l : C.Letter) (e : Fin 2) :
    ZOp (E := E) (Aform k r j hj l e) := by
  unfold Aform
  split_ifs
  · exact zop_zero
  · exact (zop_AZ hR _ _ _ _ _ _ _).cmul contDiffOn_invDet
  · exact (zop_AvZ hR _ _ _ _ _ _ _).cmul contDiffOn_invConjDet
end Formalism.FourierDecayAlt.P.WirtingerOperators
