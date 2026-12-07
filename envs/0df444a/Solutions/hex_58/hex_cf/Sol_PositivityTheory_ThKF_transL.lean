-- Prove2me | solution 1 for PositivityTheory.ThKF.transL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:37:01.696215+00:00
-- url     : https://prove2.me/submissions/d3e4a380-e857-4d8d-9f26-f98c8a73dfcc

import Definitions.hex_90.hex_06.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_ActsComp
import Definitions.hex_49.hex_7b.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_RinfZero
import Definitions.hex_48.hex_38.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_CountableCompactOpen
import Definitions.hex_a1.hex_9e.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_CommuteConj
import Theorems.hex_78.hex_d4.Thm_PositivityTheory_ThKF_transK
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_c3.hex_70.Thm_Formalism_HC_HostRaw_ActsAs_unique
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_7f.hex_fb.Thm_Formalism_IndefR_FWT_RhoIs_unique
import Theorems.hex_89.hex_a6.Thm_Formalism_IndefR_Lift_IsAdjOf_unique
import Theorems.hex_20.hex_f5.Thm_Formalism_IndefR_Lift_IsBu_unique
import Theorems.hex_f3.hex_37.Thm_Formalism_IndefR_Lift_IsIo_unique
import Theorems.hex_67.hex_a5.Thm_Formalism_IndefR_Lift_IsKap_unique
import Theorems.hex_2c.hex_cd.Thm_Formalism_IndefR_Lift_IsLamP_unique
import Theorems.hex_f3.hex_0f.Thm_Formalism_IndefR_Lift_IsThetaP_unique
import Theorems.hex_81.hex_cb.Thm_Formalism_L2_Host_ActsAs_unique
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_77.hex_b2.Thm_GlobalTheory_CMVal_ExpAt_unique
import Theorems.hex_c8.hex_b5.Thm_GlobalTheory_CMVal_IsHeckeL_unique
import Theorems.hex_bf.hex_2a.Thm_GlobalTheory_CMVal_IsLatSum_unique
import Theorems.hex_f3.hex_1c.Thm_GlobalTheory_CMVal_IsToricSum_unique
import Theorems.hex_74.hex_c7.Thm_GlobalTheory_Cartier_SecMaps_unique
import Theorems.hex_31.hex_0c.Thm_GlobalTheory_Cont_CoeffAt_unique
import Theorems.hex_d9.hex_30.Thm_GlobalTheory_Cont_HolValueAt_unique
import Theorems.hex_16.hex_d7.Thm_GlobalTheory_Cont_ValueAt_unique
import Theorems.hex_45.hex_7c.Thm_GlobalTheory_Dec_IsFdegG_unique
import Theorems.hex_cf.hex_0b.Thm_GlobalTheory_Dec_IsOpOf_unique
import Theorems.hex_3d.hex_38.Thm_GlobalTheory_Eis_EisCoeffAt_unique
import Theorems.hex_1e.hex_9b.Thm_GlobalTheory_Eis_EisValueAt_unique
import Theorems.hex_5e.hex_d4.Thm_GlobalTheory_Eis_ZetaCoeffAt_unique
import Theorems.hex_65.hex_b6.Thm_GlobalTheory_Eis_ZetaValueAt_unique
import Theorems.hex_75.hex_73.Thm_GlobalTheory_FramedBaseChange_unique
import Theorems.hex_5f.hex_27.Thm_GlobalTheory_FunObj_IsSquareConst_unique
import Theorems.hex_51.hex_17.Thm_GlobalTheory_FunObj_SquareTriple_of_forall
import Theorems.hex_a7.hex_85.Thm_GlobalTheory_GaugeEx_HermMod_Scales_comp
import Theorems.hex_53.hex_ff.Thm_GlobalTheory_Grid_InCosetOf_unique
import Theorems.hex_d2.hex_90.Thm_GlobalTheory_Grow_IsQuotIntL1_unique
import Theorems.hex_00.hex_d6.Thm_GlobalTheory_HasQExpansion_unique
import Theorems.hex_b9.hex_18.Thm_GlobalTheory_HeckeGal_IsLAdicOf_unique
import Theorems.hex_b7.hex_4c.Thm_GlobalTheory_IdemModTwo_SplitAt_unique
import Theorems.hex_cb.hex_ad.Thm_GlobalTheory_IndefiniteRowSideFullHecke_VolumePerpendicular_IsVol_unique
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_29.hex_46.Thm_GlobalTheory_IsHilbertPoly_unique
import Theorems.hex_a3.hex_2c.Thm_GlobalTheory_LFun_HasSatGL_unique
import Theorems.hex_f6.hex_57.Thm_GlobalTheory_LFun_IsCont_unique
import Theorems.hex_25.hex_08.Thm_GlobalTheory_LFun_IsSatVecGL_unique
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_a1.hex_9e.Thm_GlobalTheory_LGrp_HasGJValue_unique
import Theorems.hex_d3.hex_30.Thm_GlobalTheory_LGrp_HasGJ_unique
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_fe.hex_08.Thm_GlobalTheory_Orb_IsCharFn_unique
import Theorems.hex_f9.hex_ed.Thm_GlobalTheory_Orb_IsGroupCoord_comp
import Theorems.hex_8b.hex_6c.Thm_GlobalTheory_Orb_IsQuotMeasure_unique
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_14.hex_32.Thm_GlobalTheory_Published_FlathFactorisation_unique
import Theorems.hex_4f.hex_e3.Thm_GlobalTheory_Published_IsArtinMap_unique
import Theorems.hex_da.hex_be.Thm_GlobalTheory_Published_IsHilbertClassField_unique
import Theorems.hex_8c.hex_dc.Thm_GlobalTheory_Published_SvN_Splits_comp
import Theorems.hex_1a.hex_31.Thm_GlobalTheory_RealInd_IsIndModel_unique
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_8f.hex_7e.Thm_GlobalTheory_RestrMeas_IsHaarProd_unique
import Theorems.hex_0a.hex_f3.Thm_GlobalTheory_SecGlue_Can_unique
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_13.hex_a5.Thm_GlobalTheory_SecRingIso_Corresp_unique
import Theorems.hex_74.hex_bd.Thm_GlobalTheory_SecRingIso_FnCorresp_unique
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_18.hex_9c.Thm_GlobalTheory_StepData_IsColChar_unique
import Theorems.hex_9e.hex_c5.Thm_GlobalTheory_TorusUnit_IsCharNear_unique
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_66.hex_da.Thm_GlobalTheory_UU_CubWeil_unique
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_7f.hex_54.Thm_GlobalTheory_UU_TorusCompat_unique
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_4e.hex_57.Thm_GlobalTheory_WeilM_IsTilde_unique
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map
import Theorems.hex_26.hex_35.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_unique
import Theorems.hex_bb.hex_69.Thm_PositivityTheory_ThKF_L2_emb
import Theorems.hex_78.hex_f6.Thm_PositivityTheory_ThKF_sinf_ext
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKF
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {n d : ℕ} {X X₂ : Spc F E n} {W W₂ : Spc F E d} {B : Base F E} {M : Model σ X W} {M₂ : Model σ (reS X X₂) (reS W W₂)}
  {χX χW : Chr F E} {om : Rep σ X W} {r s r' s' : ℕ}
namespace PositivityTheory.ThKF
theorem _root_.solution (hO : ArchOp) (hL : ArchLie) (hQ : ArchUniq) (hp : IsPair B M χX χW om r s r' s')
    (hp₂ : IsPair B M₂ χX χW om r s r' s') {g h T} (hT : IsArchOp om (g, h) T)
    (hP : (M₂.Pol B.ψ B.emb).map (T : _ →ₗ[ℂ] _) = M.Pol B.ψ B.emb) {γ δ γ₂ δ₂} (hγ : γ ∈ Lines σ X) (hδ : δ ∈ Lines σ W)
    (hγ₂ : γ₂ ∈ Lines σ X) (hδ₂ : δ₂ ∈ Lines σ W) (e : ∀ t, (γ t, δ t) * (g, h) = (g, h) * (γ₂ t, δ₂ t))
    {f f₁ : SInf F (Fin n × Fin d)} (hf : f ∈ M₂.Pol B.ψ B.emb)
    (ha : ActsD (evI F) (fun t => om (γ₂ (Multiplicative.ofAdd t), δ₂ (Multiplicative.ofAdd t))) f f₁) :
    ActsD (evI F) (fun t => om (γ (Multiplicative.ofAdd t), δ (Multiplicative.ofAdd t))) (T f) (T f₁) := by
  have hO' := hO
  choose op hop _ using hO F E σ B n d X W M χX χW om r s r' s' hp
  obtain ⟨z, -, z2, z3⟩ := hL F E σ B n d _ _ M₂ χX χW om r s r' s' hp₂ γ₂ hγ₂ δ₂ hδ₂
    (fun t => op _ (hγ₂.2 _) _ (hδ₂.2 _)) (fun t => hop _ _ _ _) f hf
  obtain ⟨y, -, y2, y3⟩ := hL F E σ B n d X W M χX χW om r s r' s' hp γ hγ δ hδ
    (fun t => op _ (hγ.2 _) _ (hδ.2 _)) (fun t => hop _ _ _ _) (T f) (hP ▸ ⟨f, hf, rfl⟩)
  rw [(hQ F _ f f₁ z).2 _ ha z2, sinf_ext (f := T z) (g := y) fun L => ?_]
  · exact y2
  refine HasDerivAt.unique (z3 (L.comp T)) ?_
  refine (y3 L).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
  exact congrArg L ((hQ F _ _ _ _).1 _ (transK hO' hQ hp hT (hγ.2 _) (hδ.2 _) (e _) ((hop _ _ _ _).2 f)) ((hop _ _ _ _).2 _))
end PositivityTheory.ThKF
