-- Prove2me | solution 1 for UpperTheory.Zero.LLC.artEx
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T13:31:42.621202+00:00
-- url     : https://prove2.me/submissions/e94eba1a-9a36-4c2f-8eb9-eeea4796c1d8

import Definitions.hex_72.hex_39.Def_Development_AutomorphicArithmetic_Foundations_LocalLanglands_RecTTransport
import Definitions.hex_8b.hex_21.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalArtinExistsHolds
import Definitions.hex_1b.hex_60.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GlobalArtinReciprocityHolds
import Definitions.hex_99.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GlobalArtinLocalIdeleInjective
import Definitions.hex_f1.hex_22.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ChevalleyUnits
import Definitions.hex_61.hex_4d.Def_Development_AutomorphicArithmetic_Foundations_LocalLanglands_LocalCentralUnits_ArtEx
import Theorems.hex_67.hex_db.Thm_GlobalTheory_ArtinLocalInj_artin_localIdele_injective
import Theorems.hex_a2.hex_a7.Thm_GlobalTheory_EllipticCM_IsAnalyticIso_ext
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_c6.hex_c1.Thm_GlobalTheory_globalArtinReciprocity_holds
import Theorems.hex_6e.hex_2e.Thm_GlobalTheory_localArtinExists_holds
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans
import Theorems.hex_26.hex_e6.Thm_P2M_GlobalTheory_Published_chevalleyUnits__c185c01dc263


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

namespace UpperTheory.Zero.LLC
theorem _root_.solution :
    UpperTheory.Zero.LLC.ArtEx := by
  intro E Ω _ _ _ _ _ A w h
  obtain ⟨a, ha⟩ := GlobalTheory.localArtinExists_holds E Ω A w h
  refine ⟨a, ha, fun b hb => ?_⟩
  obtain ⟨art, hart⟩ := GlobalTheory.globalArtinReciprocity_holds E Ω
  have hinj := GlobalTheory.ArtinLocalInj.artin_localIdele_injective GlobalTheory.Published.chevalleyUnits' E Ω art hart w
  refine MonoidHom.ext fun σ => hinj ?_
  exact (hb.glob art hart σ).trans (ha.glob art hart σ).symm
end UpperTheory.Zero.LLC
