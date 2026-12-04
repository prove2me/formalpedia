-- Prove2me | solution 1 for CompanionTheory.NFCpt.nfDomPtwC_of_open
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T18:51:48.905934+00:00
-- url     : https://prove2.me/submissions/3f2c4263-da44-465e-ab29-eaa49c90a5d5

import Definitions.hex_f2.hex_8d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFDomS
import Definitions.hex_8e.hex_59.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFLeibMain
import Definitions.hex_d2.hex_ee.Def_CompanionTheory_AutomorphicTheory_DiscreteGroupWaves_NFCoreC
import Theorems.hex_07.hex_fd.Thm_CompanionTheory_NFCpt_nFCoreNC_of_cut
import Theorems.hex_b6.hex_58.Thm_CompanionTheory_NFCpt_nfDomPtwC_of_cut
import Theorems.hex_e6.hex_93.Thm_Formalism_FourierDecayAlt_P_CutBP_empty_operator_list_holds
import Theorems.hex_5b.hex_e9.Thm_Formalism_FourierDecayAlt_P_CutBP_leibniz_vector_estimate_holds
import Theorems.hex_24.hex_94.Thm_Formalism_FourierDecayAlt_P_CutBP_operator_multiplication_admissible
import Theorems.hex_8b.hex_b1.Thm_Formalism_FourierDecayAlt_P_CutBP_trace_norm_bound_constant_one
import Theorems.hex_20.hex_8e.Thm_Formalism_FourierDecayAlt_P_CutBP_truncated_supremum_bound_holds
import Theorems.hex_31.hex_c5.Thm_Formalism_FourierDecayAlt_P_CutBP_unfolding_top_term_holds
import Theorems.hex_cb.hex_c6.Thm_Formalism_FourierDecayAlt_P_CutBP_vector_multiplication_holds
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
namespace CompanionTheory.NFCpt
theorem _root_.solution (hT : NFTieHatC) (hH : NFHatProdKBS) : NFDomPtwC :=
  nfDomPtwC_of_cut unfolding_top_term_holds vector_multiplication_holds truncated_supremum_bound_holds leibniz_vector_estimate_holds
    (nFCoreNC_of_cut leibniz_vector_estimate_holds hT hH trace_norm_bound_constant_one operator_multiplication_admissible) empty_operator_list_holds
end CompanionTheory.NFCpt
