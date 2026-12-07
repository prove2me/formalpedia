-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.WirtingerOperators.LeviExponential.curveLevi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:50:51.169811+00:00
-- url     : https://prove2.me/submissions/bdc46447-d46f-4516-a699-a47e214ba49b

import Definitions.hex_77.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExpFromBlocks
import Definitions.hex_3e.hex_c3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BlockTwoApply
import Definitions.hex_8b.hex_5a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SandwichApply
import Definitions.hex_17.hex_6c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HermitianPartLevi
import Theorems.hex_6a.hex_db.Thm_P2M_Formalism_FourierDecayAlt_P_WirtingerOperators_LeviExponential_castM_mul__9a5ca6f6d021
import Theorems.hex_ba.hex_2e.Thm_Formalism_FourierDecayAlt_P_WirtingerOperators_LeviExponential_exp_levi
import Theorems.hex_c1.hex_18.Thm_Formalism_FourierDecayAlt_P_WirtingerOperators_LeviExponential_zfull_mul
import Theorems.hex_d0.hex_f9.Thm_Formalism_FourierDecayAlt_P_Ux4_mMap_mul_muP


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.WirtingerOperators Formalism.FourierDecayAlt.P.WirtingerOperators.LeviExponential
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P.LevelPointCoordinates
namespace Formalism.FourierDecayAlt.P.WirtingerOperators.LeviExponential
theorem _root_.solution : CurveLevi := by
  intro k r j hj Z τ γ x t
  rw [exp_levi hj]
  unfold x0
  rw [← castM_mul', Ux4.mMap_mul_muP, zfull_mul]
end Formalism.FourierDecayAlt.P.WirtingerOperators.LeviExponential
