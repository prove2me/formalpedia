-- Prove2me | solution 1 for UpperTheory.V.Z.ImaginaryQuadraticEtaCharacter.anEx
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-19T01:55:45.635909+00:00
-- url     : https://prove2.me/submissions/7a41afa4-2a64-4f44-8dfc-6ece5a18508b

import Definitions.hex_5a.hex_d8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_LeviSmoothLocalization_AdjointEta
import Definitions.hex_4a.hex_ad.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_CyclicCharacterEigen_CoefZero
import Definitions.hex_cb.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_SquareIntegrable_Loc2
import Definitions.hex_c9.hex_06.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_RsOf
import Definitions.hex_15.hex_87.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_EulOf
import Definitions.hex_e1.hex_56.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_LeviSmoothLocalization_PrincipalSeriesMatching_AnEx
import Theorems.hex_44.hex_44.Thm_Ad3P_sEig
import Theorems.hex_25.hex_2f.Thm_Ad3_R_rs_of
import Theorems.hex_df.hex_32.Thm_Ad3_S_anOf
import Theorems.hex_24.hex_c9.Thm_Ad3_S_eulOf
import Theorems.hex_89.hex_e1.Thm_Ad3_S_shim
import Theorems.hex_65.hex_5f.Thm_Ad3_loc2
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk
import Theorems.hex_a6.hex_70.Thm_Formalism_L2_SG_Pf_ChiNHomPf_hfe
import Theorems.hex_a3.hex_38.Thm_Formalism_L2_SG_Pf_ChiNMul_hfe
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_f9.hex_24.Thm_GlobalTheory_CompanionTheory_AdjointLift_anOf
import Theorems.hex_eb.hex_87.Thm_GlobalTheory_Fc_Built_intro
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_10.hex_d7.Thm_GlobalTheory_Svd_StdTie_intro
import Theorems.hex_96.hex_f8.Thm_PI_TermsAtPtFiniteW_LeviW_hfe
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.ImaginaryQuadraticEtaCharacter
namespace UpperTheory.V.Z.ImaginaryQuadraticEtaCharacter
theorem _root_.solution : AnEx := by
  intro hp k N _ hk χ hχ g
  obtain ⟨hf, he⟩ := Ad3P.sEig k N hk χ g
  obtain ⟨D, rfl, hs, hfe⟩ := Ad3.R.rs_of Ad3.loc2 k N hk χ hχ g.f g.a hf he (hp k N hk χ hχ g)
  rcases Ad3.S.anOf g.a D hfe (Ad3.S.eulOf Ad3.S.shim N χ D g.f g.a hf he hs) with h | h
  · exact Or.inl h
  · exact Or.inr ⟨D, rfl, hs, h⟩
end UpperTheory.V.Z.ImaginaryQuadraticEtaCharacter
