-- Prove2me | solution 2 for CompanionTheory.NFCpt.nfTopDomAll_of_C
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-05T19:46:39.839005+00:00
-- url     : https://prove2.me/submissions/e49f6fbd-5265-467b-8a97-ccef7846a73d

import Definitions.hex_c6.hex_4e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFMainS
import Definitions.hex_d2.hex_ee.Def_CompanionTheory_AutomorphicTheory_DiscreteGroupWaves_NFCoreC
import Definitions.hex_42.hex_3f.Def_CompanionTheory_AutomorphicTheory_DiscreteGroupWaves_NFDomC
import Theorems.hex_0d.hex_f3.Thm_CompanionTheory_NFCpt_nfTopDomAll_of_ptwC
import Theorems.hex_4a.hex_1a.Thm_CompanionTheory_NFCpt_nfDomPtwC_of_open
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CompanionTheory CompanionTheory.NFCpt
open Formalism.FourierDecayAlt Formalism.QuantumDeterminants Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP Filter Topology MeasureTheory
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace CompanionTheory.NFCpt
theorem _root_.solution (hT : NFTieHatC) (hH : NFHatProdKBS) (hJ : NFJCutFF) : NFTopDomAll :=
  nfTopDomAll_of_ptwC (nfDomPtwC_of_open hT hH) hJ
end CompanionTheory.NFCpt
