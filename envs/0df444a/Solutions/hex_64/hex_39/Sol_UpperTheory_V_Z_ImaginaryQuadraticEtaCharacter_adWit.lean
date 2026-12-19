-- Prove2me | solution 1 for UpperTheory.V.Z.ImaginaryQuadraticEtaCharacter.adWit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-19T06:44:54.435346+00:00
-- url     : https://prove2.me/submissions/23721ff2-3b8d-40da-a05d-9c24d4254d97

import Definitions.hex_5a.hex_d8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_LeviSmoothLocalization_AdjointEta
import Definitions.hex_9f.hex_a1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_LeviSmoothLocalization_PrincipalSeriesMatching_SumCardLe
import Definitions.hex_e3.hex_bf.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_LeviSmoothLocalization_PrincipalSeriesMatching_AdSysOf
import Definitions.hex_e1.hex_56.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_LeviSmoothLocalization_PrincipalSeriesMatching_AnEx
import Definitions.hex_44.hex_df.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_LeviSmoothLocalization_PrincipalSeriesMatching_NotDih
import Definitions.hex_e3.hex_a3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_LeviSmoothLocalization_PrincipalSeriesMatching_AdWit
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_bd.hex_93.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_hA
import Theorems.hex_eb.hex_87.Thm_GlobalTheory_Fc_Built_intro
import Theorems.hex_ed.hex_d6.Thm_GlobalTheory_FiltrationEquivalenceRelation_IsPr_hw
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_10.hex_d7.Thm_GlobalTheory_Svd_StdTie_intro
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_92.hex_32.Thm_UpperTheory_V_Z_ImaginaryQuadraticEtaCharacter_adK
import Theorems.hex_6b.hex_f0.Thm_UpperTheory_V_Z_ImaginaryQuadraticEtaCharacter_adSysOf
import Theorems.hex_74.hex_52.Thm_UpperTheory_V_Z_ImaginaryQuadraticEtaCharacter_anEx
import Theorems.hex_92.hex_60.Thm_UpperTheory_V_Z_ImaginaryQuadraticEtaCharacter_notDih


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Polynomial UpperTheory.V UpperTheory.V.Z.Gam UpperTheory.V.Z.ImaginaryQuadraticEtaCharacter
namespace UpperTheory.V.Z.ImaginaryQuadraticEtaCharacter
theorem _root_.solution :
    UpperTheory.V.Z.ImaginaryQuadraticEtaCharacter.AdWit := by
  intro hp l _ Ω _ _ _ ι k hk ρ hc hi hf K _ _ _ _ hd P ha w
  obtain ⟨N, _, χ, g, hχ, _, hr⟩ := hf
  rcases UpperTheory.V.Z.ImaginaryQuadraticEtaCharacter.anEx hp k N hk χ hχ g with hD | ⟨D, rfl, hs, hA⟩
  · exact absurd hD (UpperTheory.V.Z.ImaginaryQuadraticEtaCharacter.notDih l Ω ι _ N χ g ρ hc hi hr)
  · have hsys := UpperTheory.V.Z.ImaginaryQuadraticEtaCharacter.adSysOf l Ω ι N χ D g ρ hr hs K P ha
    have hw : w.asIdeal.LiesOver (w.under (𝓞 ℚ)).asIdeal := ⟨rfl⟩
    exact (UpperTheory.V.Z.ImaginaryQuadraticEtaCharacter.adK K hd D hA P hsys (w.under (𝓞 ℚ)) ⟨w, hw⟩).1
end UpperTheory.V.Z.ImaginaryQuadraticEtaCharacter
