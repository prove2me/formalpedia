-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutBP.CompactFormNormalFormDomination.nfTopDomAll_of_tieC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-18T23:49:49.820414+00:00
-- url     : https://prove2.me/submissions/a2cd51ed-aa6d-4cbb-a259-24b7ac872c1e

import Definitions.hex_f8.hex_2e.Def_CompanionTheory_AutomorphicTheory_CompactTopologicalForms_FinalS
import Definitions.hex_42.hex_3f.Def_CompanionTheory_AutomorphicTheory_DiscreteGroupWaves_NFDomC
import Definitions.hex_72.hex_a7.Def_CompanionTheory_AutomorphicTheory_LocalBesselUniqueness_NFJCutFF
import Definitions.hex_10.hex_6b.Def_CompanionTheory_AutomorphicTheory_LocalBesselUniqueness_NFHatProdKBS
import Definitions.hex_a5.hex_06.Def_CompanionTheory_AutomorphicTheory_CompactTopologicalForms_FinalC
import Theorems.hex_95.hex_76.Thm_CompanionTheory_NFCpt_nfTopDomAll_of_C
import Theorems.hex_2e.hex_0f.Thm_Formalism_FourierDecayAlt_P_CutBP_LimitNormalForms_normal_form_hat_product_bessel
import Theorems.hex_85.hex_d8.Thm_Formalism_FourierDecayAlt_P_CutBP_LimitNormalForms_normal_form_jacobi_cutoff
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP Formalism.FourierDecayAlt.P.CutBP.CompactFormNormalFormDomination
open Formalism.FourierDecayAlt Formalism.QuantumDeterminants Filter Topology MeasureTheory
noncomputable section
namespace Formalism.FourierDecayAlt.P.CutBP.CompactFormNormalFormDomination
theorem _root_.solution (hT : CompanionTheory.NFCpt.NFTieHatC) : NFTopDomAll :=
  CompanionTheory.NFCpt.nfTopDomAll_of_C hT LimitNormalForms.normal_form_hat_product_bessel LimitNormalForms.normal_form_jacobi_cutoff
end Formalism.FourierDecayAlt.P.CutBP.CompactFormNormalFormDomination
