-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.SignAntidiagonal.chain_first_of_parts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T04:53:44.439858+00:00
-- url     : https://prove2.me/submissions/8c4bff31-6b03-46e3-b76f-0e89bab1bad1

import Definitions.hex_de.hex_c5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChainFirstIdentity
import Definitions.hex_93.hex_11.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_UnitaryWeylNormalHolds
import Definitions.hex_51.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RightDerivativeRulePsi
import Theorems.hex_89.hex_23.Thm_Formalism_FourierDecayAlt_P_SignAntidiagonal_chain_first_identity


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.SignAntidiagonal
open Formalism.FourierDecayAlt.C3 Formalism.REAL Formalism.QuantumDeterminants
namespace Formalism.FourierDecayAlt.P.SignAntidiagonal
theorem _root_.solution : LastColumnChainFromComponents := by
  unfold LastColumnChainFromComponents
  intros
  exact chain_first_identity
end Formalism.FourierDecayAlt.P.SignAntidiagonal
