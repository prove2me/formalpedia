-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBQ.rn_neg_eq_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T18:15:27.062015+00:00
-- url     : https://prove2.me/submissions/71730a2c-1d7c-4e4b-aacf-8784b302dce2

import Definitions.hex_f6.hex_ec.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CornerBlockActionInvariant
import Definitions.hex_30.hex_ea.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SigmaFiniteOfHaar
import Definitions.hex_02.hex_65.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HermitianFormRankZeroApply
import Definitions.hex_2f.hex_1a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StrictUpperNeg
import Definitions.hex_ba.hex_47.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NegMulCCancel
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_11.hex_9f.Thm_Formalism_FourierDecayAlt_P_PBM_rn_mul_neg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBQ
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
variable {k p ρ : ℕ}
attribute [local instance] Formalism.FourierDecayAlt.P.PBQ.bsS
attribute [local instance] Formalism.FourierDecayAlt.P.PBQ.bsRC
attribute [local instance] Formalism.FourierDecayAlt.P.PBQ.bsRC2
namespace Formalism.FourierDecayAlt.P.PBQ
theorem _root_.solution (x : U.RC k p ρ) : U.Rn k p ρ (-x) = (U.Rn k p ρ x)⁻¹ :=
  (Matrix.inv_eq_right_inv (PBM.rn_mul_neg x)).symm
end Formalism.FourierDecayAlt.P.PBQ
