-- Prove2me | solution 1 for Formalism.NOK.nok_all
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T18:38:27.118626+00:00
-- url     : https://prove2.me/submissions/347f1ed8-ba9e-41fc-b6bc-1385e0e000f1

import Definitions.hex_ac.hex_84.Def_Formalism_GaussValuationBounds_GaussValueContraction_ExponentSumIdentity
import Definitions.hex_14.hex_78.Def_Formalism_GaussValuationBounds_GaussValueContraction_WStepContract
import Definitions.hex_39.hex_ff.Def_Formalism_GaussValuationBounds_GaussValueContraction_SigBound
import Definitions.hex_89.hex_17.Def_Formalism_GaussValuationBounds_GaussValueContraction_TruncationExponentBounds
import Definitions.hex_5a.hex_d5.Def_Formalism_GaussValuationBounds_GaussValueContraction_GaussValueContractionProofFactVariant
import Definitions.hex_f0.hex_f7.Def_Formalism_GaussValuationBounds_GaussValueContraction_PhiIterXProof
import Definitions.hex_7a.hex_7e.Def_Formalism_GaussValuationBounds_GaussValueContraction_GaussValueContractionProofFactBis
import Definitions.hex_06.hex_79.Def_Formalism_GaussValuationBounds_GaussValueContraction_KapBoundProof
import Definitions.hex_b4.hex_ad.Def_Formalism_GaussValuationBounds_GaussValueContraction_GaussMul
import Definitions.hex_13.hex_18.Def_Formalism_GaussValuationBounds_GaussValueContraction_GaussBasic
import Definitions.hex_08.hex_bb.Def_Formalism_GaussValuationBounds_GaussValueContraction_LemmaCVal
import Definitions.hex_06.hex_01.Def_Formalism_GaussValuationBounds_NokLemmaCVal
import Theorems.hex_2d.hex_e3.Thm_Formalism_NOK_nok_LemmaCVal
import Theorems.hex_78.hex_24.Thm_Formalism_NOK_cjExist_proof
import Theorems.hex_22.hex_e4.Thm_Formalism_NOK_dSat_proof
import Theorems.hex_37.hex_d9.Thm_Formalism_NOK_dUDeg_proof
import Theorems.hex_c3.hex_f6.Thm_Formalism_NOK_delVal_proof
import Theorems.hex_fc.hex_eb.Thm_Formalism_NOK_eTotal_proof
import Theorems.hex_51.hex_a4.Thm_Formalism_NOK_expNonzero_proof
import Theorems.hex_3e.hex_33.Thm_Formalism_NOK_exponentSumIdentity
import Theorems.hex_cc.hex_44.Thm_Formalism_NOK_gaussValueContraction_proof_fact_alt
import Theorems.hex_cb.hex_74.Thm_Formalism_NOK_gaussValueContraction_proof_fact_bis
import Theorems.hex_97.hex_2c.Thm_Formalism_NOK_gaussValueContraction_proof_fact_form
import Theorems.hex_36.hex_b0.Thm_Formalism_NOK_gaussValueContraction_proof_fact_variant
import Theorems.hex_4f.hex_94.Thm_Formalism_NOK_kapBound_proof
import Theorems.hex_dc.hex_5a.Thm_Formalism_NOK_phiIterX_proof
import Theorems.hex_34.hex_27.Thm_Formalism_NOK_powMemSpanOfLe
import Theorems.hex_fe.hex_52.Thm_Formalism_NOK_powMemSpanPow
import Theorems.hex_b0.hex_ba.Thm_Formalism_NOK_psIdeal_proof
import Theorems.hex_3e.hex_c7.Thm_Formalism_NOK_scaledPowMemSpan
import Theorems.hex_d7.hex_ba.Thm_Formalism_NOK_sigBound_proof
import Theorems.hex_3f.hex_c6.Thm_Formalism_NOK_slopeNum_proof
import Theorems.hex_d8.hex_3f.Thm_Formalism_NOK_truncationExponentBounds
import Theorems.hex_25.hex_91.Thm_Formalism_NOK_wCut_proof
import Theorems.hex_0f.hex_ad.Thm_Formalism_NOK_wCycle_proof
import Theorems.hex_f7.hex_bf.Thm_Formalism_NOK_wThin_proof


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.NOK
namespace Formalism.NOK
theorem _root_.solution :
    PowContent ∧ SigNum ∧ RelCoeff ∧ RelVanish ∧ Rel1 ∧ Rel2 ∧ PhiIterX ∧ PsIdeal ∧ DelVal ∧
    DSat ∧ DUDeg ∧ LemmaCVal ∧ ExpNonzero ∧ KapBound ∧ WCycle ∧ WThin ∧ WCut ∧ SigBound ∧
    ETotal ∧ CjExist ∧ GapPure1 ∧ GapPure2 ∧ ExponentSumIdentity ∧ SlopeNum :=
  ⟨powMemSpanPow, truncationExponentBounds, scaledPowMemSpan, powMemSpanOfLe, gaussValueContraction_proof_fact_form, gaussValueContraction_proof_fact_variant,
    phiIterX_proof, psIdeal_proof, delVal_proof, dSat_proof, dUDeg_proof, nok_LemmaCVal,
    expNonzero_proof, kapBound_proof, wCycle_proof, wThin_proof, wCut_proof, sigBound_proof,
    eTotal_proof, cjExist_proof, gaussValueContraction_proof_fact_bis, gaussValueContraction_proof_fact_alt, exponentSumIdentity, slopeNum_proof⟩
end Formalism.NOK
