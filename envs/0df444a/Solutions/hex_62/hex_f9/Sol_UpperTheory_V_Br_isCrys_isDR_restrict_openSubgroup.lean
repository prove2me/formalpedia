-- Prove2me | solution 1 for UpperTheory.V.Br.isCrys_isDR_restrict_openSubgroup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-18T16:54:56.345409+00:00
-- url     : https://prove2.me/submissions/b651b1b7-a6a0-4803-af3e-4819309580d7

import Definitions.hex_f2.hex_eb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SemisimpleLevels_LevelFRes
import Definitions.hex_4c.hex_ab.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_CrystallineBaseChange_CqStmt
import Definitions.hex_b7.hex_ad.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_CrystallineBaseChange_LevelRes
import Definitions.hex_c7.hex_ef.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_BaseChangeUnits_CentralResidueGroups_UnderCPl
import Definitions.hex_08.hex_88.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_CrystallineBaseChange_AdmRes
import Theorems.hex_3f.hex_bb.Thm_CrisAway_Bridge_CrisLoc_CrisAwayLemmas_away
import Theorems.hex_aa.hex_5b.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_dual
import Theorems.hex_e9.hex_ff.Thm_Formalism_FrobeniusOrbits_Cond_aut
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_bd.hex_93.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_hA
import Theorems.hex_9f.hex_09.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_hF
import Theorems.hex_db.hex_f5.Thm_Formalism_MainNotions_N_K_Norm_IsConjM_dual
import Theorems.hex_38.hex_0e.Thm_GlobalTheory_AdelicU_IsSplitBasis_dual
import Theorems.hex_31.hex_06.Thm_GlobalTheory_DRFil_Adapted_dual
import Theorems.hex_36.hex_cd.Thm_GlobalTheory_EX_OB_ChGood_level
import Theorems.hex_eb.hex_87.Thm_GlobalTheory_Fc_Built_intro
import Theorems.hex_b0.hex_c5.Thm_GlobalTheory_FinWeilO_IsLatRep_cont
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_05.hex_b0.Thm_GlobalTheory_FrameBiextId_hF
import Theorems.hex_ce.hex_ee.Thm_GlobalTheory_GLq_LabelModel_level
import Theorems.hex_78.hex_d2.Thm_GlobalTheory_GalChar_IsGal_cont
import Theorems.hex_13.hex_66.Thm_GlobalTheory_HermFrame_IsHermFrame_dual
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_4b.hex_0a.Thm_GlobalTheory_KeyFam_GeomInt_away
import Theorems.hex_8f.hex_b9.Thm_GlobalTheory_KeyFam_PerLev_level
import Theorems.hex_0b.hex_75.Thm_GlobalTheory_LieVB_IsEigenProj_dual
import Theorems.hex_f0.hex_54.Thm_GlobalTheory_Mem_Col2_ColIn_Ok_hm
import Theorems.hex_44.hex_a7.Thm_GlobalTheory_Mem_Col2_LevOk_level
import Theorems.hex_5b.hex_5d.Thm_GlobalTheory_Mem_Top_Ctx_Good_level
import Theorems.hex_6e.hex_30.Thm_GlobalTheory_MulSupp_level
import Theorems.hex_d2.hex_3a.Thm_GlobalTheory_SelFun_Level_level
import Theorems.hex_f0.hex_4d.Thm_GlobalTheory_SpreadGeneric_Near_away
import Theorems.hex_6b.hex_5e.Thm_GlobalTheory_SqZero_IsLieBasisOver_away
import Theorems.hex_10.hex_d7.Thm_GlobalTheory_Svd_StdTie_intro
import Theorems.hex_d4.hex_19.Thm_GlobalTheory_ThetaBundleSym_HasFactor_level
import Theorems.hex_5c.hex_c0.Thm_GlobalTheory_UT_MixedConv_level
import Theorems.hex_14.hex_3a.Thm_GlobalTheory_UT_ProdConv_level
import Theorems.hex_43.hex_8b.Thm_GlobalTheory_VB_ActsThrough_dual
import Theorems.hex_e5.hex_db.Thm_GlobalTheory_VB_IsEquivariant_dual
import Theorems.hex_19.hex_d0.Thm_GlobalTheory_WeightTwo_level
import Theorems.hex_83.hex_0e.Thm_GlobalTheory_Weight_IsConj_dual
import Theorems.hex_16.hex_58.Thm_GlobalTheory_Weight_IsSmooth_dual
import Theorems.hex_70.hex_e4.Thm_GlobalTheory_ZV_TorsBasis_of_level
import Theorems.hex_6a.hex_f2.Thm_P2M_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_SO_h__d2ef8bc85e9d
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_99.hex_b8.Thm_ReciprocityTheory_L2DbarEstimates_I_dual
import Theorems.hex_05.hex_d6.Thm_UpperTheory_MU_aut
import Theorems.hex_1f.hex_f6.Thm_UpperTheory_V_Lev_LevelF_of_level
import Theorems.hex_56.hex_10.Thm_UpperTheory_V_Lev_levelFRes
import Theorems.hex_eb.hex_d7.Thm_UpperTheory_V_Z_Bc_polK


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

namespace UpperTheory.V.Br
theorem _root_.solution :
    UpperTheory.V.Af.Hypotheses₂ → UpperTheory.V.Br.AdmRes := by
  intro hP K _ _ _ hK n hn m wt hm M hM l _ hl Ω _ _ _ _ _ _ ι r hr hirr
  have hC := UpperTheory.V.Lev.LevelF.of_level hr.level
  have hF := UpperTheory.V.Lev.levelFRes ℚ K Ω l n M m r hC
  obtain ⟨P, hreg, hA⟩ := hr.aut hC.cont K hK hirr
  obtain ⟨θ, hθ, hd⟩ := hr.dual
  obtain ⟨χ, μ, hpol, -, -⟩ := UpperTheory.V.Z.Bc.polK hP K hK n (by omega) l Ω ι r wt θ P hθ hd hA
  exact ⟨hirr, ⟨P, hreg, ⟨χ, hpol⟩, hA⟩, hF.cont, hF.away, hF.above, hr.safe⟩
end UpperTheory.V.Br
