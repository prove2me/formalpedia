-- Prove2me | solution 1 for GlobalTheory.Port.site_labels_with_stepZero_classMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T23:28:23.569028+00:00
-- url     : https://prove2.me/submissions/28257c38-6f15-4c26-ab20-da922fbeb5e7

import Mathlib
import Definitions.hex_83.hex_e5.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_JointCmpEmbeddingYAlt
import Definitions.hex_45.hex_f4.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ChartTies3Site
import Definitions.hex_6e.hex_e9.Def_Formalism_LocalToGlobal_GroupLattices_TrivialTransfer_GramTotallyDefinite
import Definitions.hex_a5.hex_a3.Def_Formalism_SharpRestriction_GrowthBounds_ChartedClasses_LocalClassDataOfTrivialStabilizers
import Definitions.hex_de.hex_d2.Def_Formalism_LocalToGlobal_GroupLattices_Joint0
import Definitions.hex_48.hex_72.Def_Formalism_LocalToGlobal_PairingIndexBounds_OrthogonalChartLevels_GramLevelZeroEqReindex
import Definitions.hex_d9.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_StabilisesColumnBaseLatticeIffFirstFactor
import Definitions.hex_a0.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SiteLabelsWithStepZeroClassMap
import Theorems.hex_a0.hex_26.Thm_Formalism_BasicNotions_DGamDef_one
import Theorems.hex_ba.hex_f1.Thm_Formalism_BasicNotions_DGamMink_chTw
import Theorems.hex_38.hex_03.Thm_Formalism_ELL_VeluCoordinateMaps_mem
import Theorems.hex_7f.hex_38.Thm_Formalism_GM_M_SSD_Good_one
import Theorems.hex_4b.hex_cf.Thm_Formalism_GM_gammaIntegralityLemmas_AllMono_one
import Theorems.hex_52.hex_35.Thm_Formalism_GM_gammaIntegralityLemmas_IsIntP_one
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_23.hex_af.Thm_Formalism_L2_Col_BasePi_mem
import Theorems.hex_fc.hex_6d.Thm_Formalism_L2_Col_GSD_Iso_card_stab
import Theorems.hex_01.hex_4e.Thm_Formalism_L2_Col_siteGood_prime_torsion
import Theorems.hex_25.hex_ba.Thm_Formalism_L2_G_Model_BC_mem
import Theorems.hex_16.hex_42.Thm_Formalism_L2_G_Triv_card_stab
import Theorems.hex_89.hex_e4.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_FS_Test_herm
import Theorems.hex_12.hex_56.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_G0_herm
import Theorems.hex_a1.hex_28.Thm_Formalism_L2_Herm_ClassTie_card_stab
import Theorems.hex_68.hex_0d.Thm_Formalism_L2_Ker_IntOff_one
import Theorems.hex_af.hex_9e.Thm_Formalism_LT_CoeffP_Bd_one
import Theorems.hex_b5.hex_b9.Thm_Formalism_MainNotions_ColumnSystems_Pf_Col_HomG_one
import Theorems.hex_dd.hex_b2.Thm_Formalism_MainNotions_ColumnSystems_Pf_HomW_one
import Theorems.hex_8c.hex_6b.Thm_Formalism_MainNotions_ColumnSystems_Pf_IsFac_one
import Theorems.hex_8b.hex_d7.Thm_Formalism_MainNotions_ColumnSystems_Pf_IsMono_one
import Theorems.hex_3e.hex_7b.Thm_Formalism_MainNotions_ColumnSystems_Pf_TCls_one
import Theorems.hex_74.hex_38.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_Rep_one
import Theorems.hex_0c.hex_5b.Thm_Formalism_MainNotions_G_KAat_IsCG_mem
import Theorems.hex_02.hex_79.Thm_Formalism_MainNotions_G_KAat_chX_stepInOf
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_0b.hex_b9.Thm_Formalism_MainNotions_LemmaBAlt_HomD_one
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_be.hex_76.Thm_Formalism_MainNotions_OrbitPlaces_KG_loc
import Theorems.hex_d5.hex_77.Thm_Formalism_MainNotions_PlaneGram_Slope_one
import Theorems.hex_ac.hex_7e.Thm_Formalism_MainNotions_Proposition5Numerics_CoefGe_one
import Theorems.hex_cf.hex_ee.Thm_Formalism_MainNotions_Proposition5Numerics_IsMH_C
import Theorems.hex_ce.hex_b3.Thm_Formalism_MainNotions_flipOneThree_Pf_QB_CoefHom_one
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_d9.hex_b1.Thm_GlobalTheory_Port_SiteD_lv_empty
import Theorems.hex_a5.hex_76.Thm_GlobalTheory_Port_fillOK_of_empty
import Theorems.hex_75.hex_5a.Thm_GlobalTheory_Port_hypTJC_site
import Theorems.hex_a6.hex_8a.Thm_PI_TwNormLat_W_herm
import Theorems.hex_37.hex_29.Thm_PI_WADVR_Sm_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G Formalism.L2.G Formalism.L2.G.Cmp Formalism.L2.Forms Formalism.UG NumberField IsDedekindDomain Matrix Formalism.MainNotions.G.CmpJ Formalism.MainNotions.G.CmpJ.AgreeLv Formalism.MainNotions.G.KAat Formalism.L2.Ker Formalism.L2.PairingIndexBounds.F GlobalTheory.Port
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.Port
set_option maxHeartbeats 4000000
namespace GlobalTheory.Port
theorem _root_.solution : ∀ {D : D7} (Gt : GatTies D) (c : LatCmp D) (g : GroupCompatibilityAll D Gt c) (u : D.what₂.Word) (w : D.what₂.places.Pl) (hg : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w)) (Tw : TwForms D) (μ : D.what₂.Tup) (Z : SiteD g.herm u w hg (Tw.fm u μ)) (Fl : Fills (D.gat u w hg)) (ht : Fl.t = D.R.t), Fl.mm = D.R.m → SiteGood Z → (∀ j, j < D.R.m → (Tw.fm u μ).KRat j) → (D.chTw u μ).DGam ∣ (D.mem u).C.DGam → ∀ (one : OneHyp ((g.forms u).cls0).toChart.lev (lev0At g u w hg).A ((g.forms u).cls0).toChart.y) (e0 : (D.mem u).C.cls 0 ≃ (D.chTw u μ).cls 0), ∃ X : LabIn (Z.inTw Fl ht Gt), ∀ a (La : (D.gat u w hg).P.Tup), X.c0.cls a La = e0 (levelZeroClass one a La) := by
  intro D Gt c g u w hg Tw μ Z Fl ht hm G rat dgam one e0
  refine ⟨labOf ⟨fun _ _ => rfl, fun j hj => chX_stepInOf hj (Z.Fo j hj) (Z.loc Fl ht j hj) (Gt.gat_pos u w hg) (Z.sameU Fl ht j hj)
    (Z.frRat Fl ht j hj) (hypTJC_site Z Fl ht G.siteGood_prime_torsion j hj), fillOK_of_empty (Z.lv_empty Fl ht)⟩ ht hm
    (clsAt0Of one e0 (fun c => Formalism.L2.G.Triv.card_stab (g.herm.lev0 u) D.host.g_prime D.host.g_ne c) _) rat dgam, fun a La => rfl⟩
end GlobalTheory.Port
