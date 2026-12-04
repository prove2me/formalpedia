-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutBP.nFCoreNS_of_open
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T18:04:09.183053+00:00
-- url     : https://prove2.me/submissions/819152e0-654d-4b45-baf5-214fcbf1e36f

import Definitions.hex_42.hex_cb.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFCoreN
import Definitions.hex_59.hex_0e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFHatProdKBStmt
import Definitions.hex_a5.hex_df.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFCoreNS
import Theorems.hex_ad.hex_f3.Thm_Formalism_FourierDecayAlt_P_CutBP_nFCoreNS_of_cut
import Theorems.hex_24.hex_94.Thm_Formalism_FourierDecayAlt_P_CutBP_operator_multiplication_admissible
import Theorems.hex_8b.hex_b1.Thm_Formalism_FourierDecayAlt_P_CutBP_trace_norm_bound_constant_one
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP
open Formalism.FourierDecayAlt Formalism.QuantumDeterminants
noncomputable section
namespace Formalism.FourierDecayAlt.P.CutBP
theorem _root_.solution (hL : NFLeibV) (hT : NFTieHatS) (hH : NFHatProdKBS) : NFCoreNS :=
  nFCoreNS_of_cut hL hT hH trace_norm_bound_constant_one operator_multiplication_admissible
end Formalism.FourierDecayAlt.P.CutBP
