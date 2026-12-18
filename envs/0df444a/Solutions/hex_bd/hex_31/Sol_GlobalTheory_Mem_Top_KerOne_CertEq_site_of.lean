-- Prove2me | solution 1 for GlobalTheory.Mem.Top.KerOne.CertEq.site_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-18T01:39:07.080486+00:00
-- url     : https://prove2.me/submissions/ca7c417f-20c2-40b3-b298-0182272f60f7

import Mathlib
import Definitions.hex_a1.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TiedColumnData
import Definitions.hex_d9.hex_25.Def_Formalism_SharpRestriction_GlobalSchurBounds_ThickPlacesCorollaryOfAnyTranslate
import Definitions.hex_93.hex_e2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FixedVectorEqOfStandardData
import Definitions.hex_4a.hex_bf.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_ComparisonZeroEmbedding
import Definitions.hex_75.hex_d8.Def_Formalism_SharpRestriction_GrowthBounds_ChartedClasses_ClsChartedLabAt
import Definitions.hex_b9.hex_c0.Def_Formalism_SharpRestriction_GrowthBounds_BaseLevels_LvSite
import Definitions.hex_6a.hex_22.Def_Formalism_SharpRestriction_GrowthBounds_ChartRank_SiteGoodPrimeTorsion
import Definitions.hex_f5.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StepTiesD
import Definitions.hex_56.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemberFormsLayerMidStepChartsConditionsStatement
import Definitions.hex_f9.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemberFormsLayerTopStepChartConditionsStatement
import Definitions.hex_0b.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsComparisonDataStepsUpToRank
import Theorems.hex_54.hex_85.Thm_GlobalTheory_Mem_Top_KerOne_CertEq_reL_reL_symm
import Theorems.hex_38.hex_03.Thm_Formalism_ELL_VeluCoordinateMaps_mem
import Theorems.hex_23.hex_af.Thm_Formalism_L2_Col_BasePi_mem
import Theorems.hex_fd.hex_fd.Thm_Formalism_L2_Col_CharT_WeilTied_ok
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_01.hex_4e.Thm_Formalism_L2_Col_siteGood_prime_torsion
import Theorems.hex_25.hex_ba.Thm_Formalism_L2_G_Model_BC_mem
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_24.hex_de.Thm_Formalism_MainNotions_G_ChF_FamTies_H
import Theorems.hex_5f.hex_fa.Thm_Formalism_MainNotions_G_ChartsLv_SiteD_frRat
import Theorems.hex_70.hex_a9.Thm_Formalism_MainNotions_G_ChartsLv_SiteD_sameU
import Theorems.hex_0c.hex_5b.Thm_Formalism_MainNotions_G_KAat_IsCG_mem
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_be.hex_76.Thm_Formalism_MainNotions_OrbitPlaces_KG_loc
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_be.hex_82.Thm_GlobalTheory_AmpleLocal_Gen_loc
import Theorems.hex_3f.hex_35.Thm_GlobalTheory_Cartier_IsRegularFn_mem
import Theorems.hex_8b.hex_7e.Thm_GlobalTheory_FormTies_ProductsShort_mem
import Theorems.hex_8a.hex_8d.Thm_GlobalTheory_IdemModTwo_SplitAt_mem
import Theorems.hex_a2.hex_2e.Thm_GlobalTheory_KuennethOne_loc
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_d0.hex_51.Thm_GlobalTheory_Mem_Col2_AdT_CongE_symm
import Theorems.hex_fe.hex_28.Thm_GlobalTheory_Mem_Top_KerTwLv_ChData_Lb_eq
import Theorems.hex_73.hex_5e.Thm_GlobalTheory_Mem_Top_KerTwLv_ChData_frRat
import Theorems.hex_c9.hex_6d.Thm_GlobalTheory_Mem_Top_KerTwLv_ChData_sameU
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.Host GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.GroupRetwisting GlobalTheory.Mem.Top.Bl NumberField IsDedekindDomain
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Mem.Top.KerOne GlobalTheory.Mem.Top.KerOne.CertEq
open Formalism.BasicNotions Formalism.MainNotions.G Formalism.MainNotions.G.CmpJ Formalism.MainNotions.G.ChartsLv Formalism.MainNotions.G.ChF Formalism.L2.G Formalism.L2.Forms
namespace GlobalTheory.Mem.Top.KerOne.CertEq
theorem _root_.solution {D : D7} (X0 : Formalism.L2.Herm.Herm0 D) (u : D.what₂.Word) (w : D.what₂.places.Pl)
    (hg : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w)) (Gt : GatTies D) (c : LatCmp D)
    (H : ∀ i (hi : i + 1 ≤ D.R.m), ∃ (Fo : FormsIn (D.fm u) (i + 1) hi) (_ : Finite Fo.Ch) (S : StepD X0 u w hg Fo),
      StepTiesD X0 u w hg hi Fo S c) :
    ∃ Z : SiteD X0 u w hg (D.fm u), ∀ (Fl : Fills (D.gat u w hg)) (ht : Fl.t = D.R.t) (i : ℕ) (hi : i + 1 ≤ D.R.m),
      StepTies hi (Z.Fo i hi) (Z.loc Fl ht i hi) Gt c := by
  choose Fo hfin S hS using H
  refine ⟨⟨Fo, hfin, S⟩, fun Fl ht i hi => ?_⟩
  obtain ⟨hT, hC, hbad, hstd, hpsi, hch, hok, hpT⟩ := hS i hi
  exact
    { frRat := SiteD.frRat _ Fl ht i hi
      sameU := SiteD.sameU _ Fl ht i hi
      hypT := hT
      bad_p := hbad
      std := hstd
      psi := hpsi
      chRat := hch
      hypC := hC
      ok := hok
      siteGood_prime_torsion := hpT
      Lb_eq := fun β => (reL_reL_symm _ _).symm }
end GlobalTheory.Mem.Top.KerOne.CertEq
