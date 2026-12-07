-- Prove2me | solution 1 for PositivityTheory.Sph.FunSieg.siegSt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T02:46:26.471481+00:00
-- url     : https://prove2.me/submissions/a465c45e-9d63-44bd-8d01-75812429f976

import Definitions.hex_1d.hex_fa.Def_Development_WeilBound_ThetaLifts_SphericalLattices_FunDefs
import Definitions.hex_81.hex_98.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_HypothesesAtTriple
import Definitions.hex_11.hex_e8.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_SiegelTransport
import Definitions.hex_ea.hex_9e.Def_Development_WeilBound_CoreStatements_LocalThetaKernels_Locpair
import Definitions.hex_af.hex_77.Def_Development_WeilBound_ThetaLifts_SphericalLattices_FunSieg
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_42.hex_7f.Thm_Formalism_IndefR_Cx_CxData_HeckeRowsC_key
import Theorems.hex_30.hex_58.Thm_Formalism_IndefR_Cx_CxData_HeckeWC_key
import Theorems.hex_70.hex_69.Thm_Formalism_IndefR_FWT_IsChosenExtremalVector_norm
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_f5.hex_07.Thm_Formalism_L2_Pj_MuVal_norm
import Theorems.hex_98.hex_ca.Thm_Formalism_SLP_P_base
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_f5.hex_63.Thm_GlobalTheory_AbLaw_FromCube_weil
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_d9.hex_ec.Thm_GlobalTheory_AmpleLocal_IsLoc_unit
import Theorems.hex_2c.hex_83.Thm_GlobalTheory_CartanTrace_herm
import Theorems.hex_01.hex_8c.Thm_GlobalTheory_CompanionTheory_FinHeis_Implements_comp
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_f0.hex_f4.Thm_GlobalTheory_FinWeil_IsHeis_skew
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_c9.hex_e8.Thm_GlobalTheory_IsSymplecticBasisOfType_isUnit
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map
import Theorems.hex_fe.hex_5c.Thm_PositivityTheory_ThKH_Locpair_locPairEx
import Theorems.hex_af.hex_dc.Thm_PositivityTheory_ThKH_Locrep_one_mem_UAt
import Theorems.hex_cd.hex_ce.Thm_PositivityTheory_ThK_PT_actsW
import Theorems.hex_14.hex_fa.Thm_PositivityTheory_ThK_PT_exW
import Theorems.hex_49.hex_5c.Thm_PositivityTheory_ThK_PT_isEv_of
import Theorems.hex_d6.hex_e0.Thm_PositivityTheory_ThK_PT_isField_Ev
import Theorems.hex_ce.hex_a7.Thm_PositivityTheory_ThK_PT_isHerm_loc
import Theorems.hex_c0.hex_71.Thm_PositivityTheory_ThK_PT_isLagr_loc
import Theorems.hex_0e.hex_31.Thm_PositivityTheory_ThK_PT_isQuad_Ev
import Theorems.hex_b0.hex_00.Thm_PositivityTheory_ThK_PT_isSkew_loc
import Theorems.hex_14.hex_fa.Thm_PositivityTheory_ThK_PT_psi_good
import Theorems.hex_28.hex_87.Thm_PositivityTheory_ThK_siegel_transport
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_80.hex_bb.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimC_key
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.Sph
open scoped Matrix
open NumberField IsDedekindDomain Topology GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes PositivityTheory.ThK
  PositivityTheory.ThK.PT
open PositivityTheory.Sph.FunSieg
attribute [local instance] GlobalTheory.LocalData.complRel
attribute [local instance] PositivityTheory.Sph.FunSieg.locField
attribute [local instance] PositivityTheory.Sph.FunSieg.charZeroFv
attribute [local instance] PositivityTheory.Sph.FunSieg.invTwoFv
attribute [local instance] PositivityTheory.Sph.FunSieg.modTopEv
namespace PositivityTheory.Sph.FunSieg
theorem _root_.solution : SiegSt := by
  intro F E _ _ _ _ _ σ n d B X W M om χX χW P hW v w hw _ ω ρ hR m Cy hL _ l hl p hp t hpt z hz hzt u hu φ hφ
  obtain ⟨ψv, dv, χXv, χWv, omv, L⟩ := ThKH.Locpair.locPairEx F E σ n d B X W M om χX χW P hW v
  have hσ := P.base.cm
  obtain ⟨r, s, hX⟩ := P.herm
  obtain ⟨r', s', hWs⟩ := P.skew
  obtain ⟨c1, c2⟩ := psi_good P.base.std (P.base.inert v w hw).2.2 L.psi
  have a1 := isHerm_loc (v := v) hX
  have a2 := isSkew_loc (v := v) hWs
  have a3 := isLagr_loc hσ hw hWs hL
  have R := siegel_transport _ _ _ ψv (isField_Ev hw) (isQuad_Ev hσ v) c1 c2 _ _ _ _ _ _ dv _ _ _ a1 a2 a3 L.weil.1
  obtain ⟨hv, ehv⟩ := exW L hp
  have eω : ω (1, p) φ = omv.comp (MonoidHom.inr _ _) hv φ :=
    (actsW L hp ehv hφ _).1 ((hR.acts 1 (one_mem_UAt X v) p hp φ hφ (ω (1, p) φ)).2 rfl)
  by_cases h0 : ∃ φ ∈ SB (Fin n × Fin d → Fv F v), l φ ≠ 0
  · have hdet : IsUnit (t.map (compFin F E v)).det := by
      rw [← hzt]; exact (Units.map (compFin F E v).toMonoidHom z).isUnit
    let tv : GL (Fin m) (Ev E v) := ((Matrix.isUnit_iff_isUnit_det _).2 hdet).unit
    have htv : (tv : Matrix (Fin m) (Fin m) (Ev E v)) = t.map (compFin F E v) := rfl
    have hdt : Matrix.GeneralLinearGroup.det tv = Units.map (compFin F E v).toMonoidHom z :=
      Units.ext (by rw [Matrix.GeneralLinearGroup.val_det_apply, htv]; exact hzt.symm)
    have hpv : ((hv : GL (Fin d) (Ev E v)) : Matrix (Fin d) (Fin d) (Ev E v)) * Cy.map (compFin F E v) =
        Cy.map (compFin F E v) * (tv : Matrix (Fin m) (Fin m) (Ev E v)) := by
      rw [show ((hv : GL (Fin d) (Ev E v)) : Matrix (Fin d) (Fin d) (Ev E v)) = hv.1.1 from rfl, ← ehv, htv,
        ← Matrix.map_mul, ← Matrix.map_mul, hpt]
    have hu' : Units.map (Algebra.norm (Fv F v) : Ev E v →* Fv F v) (Matrix.GeneralLinearGroup.det tv) = u :=
      Units.ext (by rw [hdt, hu]; rfl)
    have key := R l (Set.mem_univ _) (isEv_of L hL.supp hl h0).2 hv tv hpv φ hφ
    rw [eω, key, hu', hdt, L.chX z hz, Fintype.card_fin]
  · push Not at h0
    rw [h0 _ (hR.pres 1 (one_mem_UAt X v) p hp φ hφ), h0 φ hφ, mul_zero]
end PositivityTheory.Sph.FunSieg
