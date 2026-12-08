-- Prove2me | solution 1 for GlobalTheory.PackGlob.component_of_auxiliary_embedding
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-08T00:02:55.594054+00:00
-- url     : https://prove2.me/submissions/c7f08442-ff1b-4080-a0c9-fd489c2bd9b6

import Mathlib
import Definitions.hex_f6.hex_16.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_DepthPays
import Definitions.hex_72.hex_d9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ProjExists
import Definitions.hex_16.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_Adapted
import Definitions.hex_0d.hex_15.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsUnitaryEmbeddingStabilizer
import Definitions.hex_20.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IntegralRealUnitaryHaarEqProdUpqHaar
import Definitions.hex_02.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RealVectorsAllPlacesOfLocalData
import Theorems.hex_6a.hex_8d.Thm_GlobalTheory_PackGlob_cmp_mul
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_69.hex_1c.Thm_Formalism_L2_Host_Frame_exists
import Theorems.hex_e8.hex_68.Thm_Formalism_L2_Host_HostTied_exists
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_37.hex_96.Thm_GlobalTheory_FockCompare_RealAction_infMat_mem_UH
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_ad.hex_80.Thm_GlobalTheory_PointAtPlaceHom_atTau_laws
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_16.hex_63.Thm_GlobalTheory_RealType_unitaryEmbedding_mul
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_7e.hex_62.Thm_GlobalTheory_SecRingIso_FnCorresp_exists
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_35.hex_ab.Thm_GlobalTheory_T_adelicUnitary_realPoints_structure_realPlaces
import Theorems.hex_ab.hex_eb.Thm_GlobalTheory_ThFr_Gauss_one_mem
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_21.hex_37.Thm_GlobalTheory_UnitaryEmbeddingGroup_map_eq_one_iff
import Theorems.hex_85.hex_5f.Thm_GlobalTheory_UnitaryEmbeddingProperties_unitaryEmbedding_mul
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_fb.hex_fe.Thm_Reformulated_AutPerF_AcrisZero_map_map
import Theorems.hex_80.hex_66.Thm_Reformulated_AutPerF_Acris_map_map
import Theorems.hex_05.hex_9b.Thm_Reformulated_AutPerF_AinfInv_map_map
import Theorems.hex_8e.hex_96.Thm_Reformulated_AutPerF_Ainf_map_map
import Theorems.hex_0e.hex_c4.Thm_Reformulated_AutPerF_BcrisPlus_map_map
import Theorems.hex_79.hex_f6.Thm_Reformulated_AutPerF_Bcris_map_map
import Theorems.hex_fb.hex_8f.Thm_Reformulated_AutPerF_BdR_map_map
import Theorems.hex_93.hex_55.Thm_Reformulated_AutPerF_Bst_map_map
import Theorems.hex_3c.hex_9b.Thm_Reformulated_AutPerF_PFlat_map_map
import Theorems.hex_82.hex_bd.Thm_Reformulated_AutPerF_Tilt_map_map
import Theorems.hex_d8.hex_d6.Thm_Reformulated_AutPerF_tateModule_map_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.Grow
open GlobalTheory.IndefiniteRowSideFullHecke.LevelPlusSubgroup (coefPlus Cols SizeRows)
open GlobalTheory.ChainFr GlobalTheory.SepRows GlobalTheory.SepPer Matrix
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.PackGlob
open GlobalTheory.PackLoc
variable {D : D7}
private theorem cmp_eq_map (θ : InfFam D) {V : HSp D} (τ : D.what₂.Tau) (x : GA D V) :
    GlobalTheory.SepPer.cmp θ τ x = (matHom V x).1.map
      ((θ τ).comp (Algebra.TensorProduct.map (fstA D.host.F) (AlgHom.id D.host.F D.host.E)).toRingHom) := by
  unfold GlobalTheory.SepPer.cmp infMat
  rw [Matrix.map_map]
  rfl
end GlobalTheory.PackGlob
end
end

set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.Grow
open GlobalTheory.IndefiniteRowSideFullHecke.LevelPlusSubgroup (coefPlus Cols SizeRows)
open GlobalTheory.ChainFr GlobalTheory.SepRows GlobalTheory.SepPer Matrix
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.PackGlob
open GlobalTheory.PackLoc
variable {D : D7}
namespace GlobalTheory.PackGlob
theorem _root_.solution {θ : InfFam D} (hθ : IsInfFam θ) {Y V : HSp D} (d : HermitianOrthogonalExtensionData Y V 1 1) (τ : D.what₂.Tau) (h : GA D Y) :
    GlobalTheory.SepPer.cmp θ τ (stabilizerEmbedding d h) = embAt θ d τ (GlobalTheory.SepPer.cmp θ τ h) := by
  have hRP := (GlobalTheory.T.adelicUnitary_realPoints_structure_realPlaces D).2 θ hθ Y
  have hU : GlobalTheory.SepPer.cmp θ τ h ∈ Formalism.QuantumDeterminants.UH (gramAt D Y τ) :=
    GlobalTheory.FockCompare.RealAction.infMat_mem_UH hθ Y h τ
  have hex : ∃ x, IsAtTau θ Y τ (GlobalTheory.SepPer.cmp θ τ h) x :=
    ((GlobalTheory.PointAtPlaceHom.atTau_laws D θ hθ Y τ).1 _ hU).exists
  have hk : IsAtTau θ Y τ (GlobalTheory.SepPer.cmp θ τ h) (atTau θ Y τ (GlobalTheory.SepPer.cmp θ τ h)) := by
    unfold atTau
    rw [dif_pos hex]
    exact hex.choose_spec
  set k := atTau θ Y τ (GlobalTheory.SepPer.cmp θ τ h) with hkdef
  have h1 : GlobalTheory.SepPer.cmp θ τ (1 : GA D Y) = 1 := hRP.2.2.2.2.1 1 (one_mem _) τ
  have hkc : GlobalTheory.SepPer.cmp θ τ k = GlobalTheory.SepPer.cmp θ τ h := hk.2.1
  have hk1 : GlobalTheory.SepPer.cmp θ τ (h * k⁻¹) = 1 := by
    calc GlobalTheory.SepPer.cmp θ τ (h * k⁻¹) = GlobalTheory.SepPer.cmp θ τ h * GlobalTheory.SepPer.cmp θ τ k⁻¹ := cmp_mul θ τ h k⁻¹
      _ = GlobalTheory.SepPer.cmp θ τ k * GlobalTheory.SepPer.cmp θ τ k⁻¹ := by rw [hkc]
      _ = GlobalTheory.SepPer.cmp θ τ (k * k⁻¹) := (cmp_mul θ τ k k⁻¹).symm
      _ = 1 := by rw [mul_inv_cancel, h1]
  have hA : GlobalTheory.SepPer.cmp θ τ (stabilizerEmbedding d (h * k⁻¹)) = 1 := by
    rw [cmp_eq_map] at hk1 ⊢
    exact (GlobalTheory.UnitaryEmbeddingGroup.map_eq_one_iff d _ (h * k⁻¹)).1 hk1
  calc GlobalTheory.SepPer.cmp θ τ (stabilizerEmbedding d h) = GlobalTheory.SepPer.cmp θ τ (stabilizerEmbedding d (h * k⁻¹) * stabilizerEmbedding d k) := by
        rw [← GlobalTheory.UnitaryEmbeddingProperties.unitaryEmbedding_mul, inv_mul_cancel_right]
    _ = GlobalTheory.SepPer.cmp θ τ (stabilizerEmbedding d (h * k⁻¹)) * GlobalTheory.SepPer.cmp θ τ (stabilizerEmbedding d k) := cmp_mul θ τ _ _
    _ = GlobalTheory.SepPer.cmp θ τ (stabilizerEmbedding d k) := by rw [hA, one_mul]
    _ = embAt θ d τ (GlobalTheory.SepPer.cmp θ τ h) := rfl
end GlobalTheory.PackGlob
