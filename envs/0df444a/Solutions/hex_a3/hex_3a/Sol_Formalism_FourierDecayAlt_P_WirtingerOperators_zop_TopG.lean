-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.WirtingerOperators.zop_TopG
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T02:35:54.485834+00:00
-- url     : https://prove2.me/submissions/bf35aa4b-e47e-4b0d-9414-14d1c6fe12b7

import Definitions.hex_12.hex_82.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ContDiffOfSnd
import Definitions.hex_78.hex_97.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ContDiffOnInvConjDet
import Theorems.hex_9e.hex_2e.Thm_Formalism_FourierDecayAlt_P_WirtingerOperators_zop_EopZ
import Theorems.hex_d6.hex_98.Thm_Formalism_FourierDecayAlt_P_WirtingerOperators_ZOp_csmul
import Theorems.hex_e4.hex_20.Thm_Formalism_FourierDecayAlt_P_WirtingerOperators_zop_id
import Theorems.hex_6e.hex_07.Thm_Formalism_FourierDecayAlt_P_WirtingerOperators_zop_zero
import Theorems.hex_8f.hex_b2.Thm_P2M_Formalism_FourierDecayAlt_P_WirtingerOperators_ZOp_add__75dcaac8774d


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
theorem _root_.solution (k r j : ℕ) (u : ℂ) (p q : Fin (2 * r + k + 1)) :
    ZOp (E := E) (TopG (EopZ k r j) u p q) := by
  have h1 : ZOp (E := E) (j := j) (fun f g => if p = q then u • f g else 0) := by
    split_ifs
    · exact zop_id.csmul u
    · exact zop_zero
  exact h1.add' (zop_EopZ hR k r j p q)
end Formalism.FourierDecayAlt.P.WirtingerOperators
