-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.SignAntidiagonal.first_expansion_of_parts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T04:50:09.074488+00:00
-- url     : https://prove2.me/submissions/af2afbf6-272b-497a-b53f-28eb40c2ae30

import Definitions.hex_de.hex_c5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChainFirstIdentity
import Definitions.hex_93.hex_11.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_UnitaryWeylNormalHolds
import Definitions.hex_51.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RightDerivativeRulePsi
import Theorems.hex_57.hex_71.Thm_Formalism_FourierDecayAlt_P_SignAntidiagonal_first_expansion_identity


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
theorem _root_.solution : ExpansionFirstCaseFromComponents := by
  unfold ExpansionFirstCaseFromComponents
  intros
  exact first_expansion_identity
end Formalism.FourierDecayAlt.P.SignAntidiagonal
