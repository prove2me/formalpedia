-- Prove2me | solution 1 for GlobalTheory.ReBase.rebase_ratio_real_part
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-19T03:11:10.040515+00:00
-- url     : https://prove2.me/submissions/f36119cf-219e-45ea-86d1-8efa15a0584f

import Definitions.hex_53.hex_bf.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_DiscreteSpectrumResidualClassification
import Definitions.hex_1e.hex_eb.Def_Development_AutomorphicArithmetic_LocalEmbeddings_ReBaseMain
import Definitions.hex_cb.hex_fc.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_BernsteinUnitaryProductIrreducible
import Definitions.hex_ae.hex_55.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_DvReBaseReal
import Definitions.hex_44.hex_89.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_DvReBaseUniq
import Definitions.hex_2a.hex_34.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_ThetaIntegralCompRightTranslate
import Definitions.hex_9f.hex_ff.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_HoweReBase
import Definitions.hex_1e.hex_73.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_HoweDuality_ReBase
import Definitions.hex_d3.hex_ff.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_DvReBaseMain
import Theorems.hex_01.hex_0e.Thm_GlobalTheory_ReBase_rebase_constants_agree
import Theorems.hex_95.hex_d0.Thm_Formalism_CyclotomicNorms_Sqf_geo
import Theorems.hex_3b.hex_98.Thm_Formalism_FourierDecayAlt_P_Dx2_Rad_std
import Theorems.hex_22.hex_bd.Thm_Formalism_FourierDecayAlt_P_HermitianFormFactor_Frame_herm
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_36.hex_e0.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_Van_l2
import Theorems.hex_23.hex_07.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_ext
import Theorems.hex_2e.hex_d1.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_ext
import Theorems.hex_79.hex_62.Thm_Formalism_FourierDecayAlt_P_RecText_geo
import Theorems.hex_9e.hex_70.Thm_Formalism_FourierDecayAlt_P_SkewHermitianParts_skew
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_83.hex_9e.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_NInt_base
import Theorems.hex_22.hex_e9.Thm_Formalism_FrobeniusOrbits_Final_real
import Theorems.hex_38.hex_0c.Thm_Formalism_HC_Der_cm
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_94.hex_b9.Thm_Formalism_L2_NG_AlgWt_Iso_trans
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_a1.hex_50.Thm_Formalism_L2_NG_IsoRep_trans
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_f2.hex_a1.Thm_Formalism_NormUnitaryCountingLemmas_Final_cb
import Theorems.hex_4f.hex_8d.Thm_Formalism_NormUnitaryCountingLemmas_Final_n1
import Theorems.hex_98.hex_ca.Thm_Formalism_SLP_P_base
import Theorems.hex_f5.hex_63.Thm_GlobalTheory_AbLaw_FromCube_weil
import Theorems.hex_a7.hex_5b.Thm_GlobalTheory_ArcPull_IsFibreIso_base
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_76.hex_a9.Thm_GlobalTheory_BigCell_skew
import Theorems.hex_1e.hex_60.Thm_GlobalTheory_BigNZ_Fam_std
import Theorems.hex_2c.hex_83.Thm_GlobalTheory_CartanTrace_herm
import Theorems.hex_b4.hex_e9.Thm_GlobalTheory_CompanionTheory_Ar_RT_acts_congr
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_35.hex_3d.Thm_GlobalTheory_DoubleCosetAdjoint_Rel_symm
import Theorems.hex_7f.hex_77.Thm_GlobalTheory_FinUniq_det_ne_zero_herm
import Theorems.hex_54.hex_1d.Thm_GlobalTheory_FinUniq_det_ne_zero_skew
import Theorems.hex_f0.hex_f4.Thm_GlobalTheory_FinWeil_IsHeis_skew
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_47.hex_a2.Thm_GlobalTheory_GalTheta_IsTr_trans
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_5c.hex_50.Thm_GlobalTheory_HeckeParts_SphAt_exists_op
import Theorems.hex_b9.hex_02.Thm_GlobalTheory_HoweGlobalPair_RealPlaceSmall_exists_op
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_3b.hex_b9.Thm_GlobalTheory_MajTransport_uat_inv
import Theorems.hex_f4.hex_df.Thm_GlobalTheory_Mem_Lift_DCalc_skew
import Theorems.hex_22.hex_a8.Thm_GlobalTheory_OneFunctional_Iso_symm
import Theorems.hex_7e.hex_eb.Thm_GlobalTheory_OneFunctional_Iso_trans
import Theorems.hex_b7.hex_75.Thm_GlobalTheory_ProdReorder_Commutes_symm
import Theorems.hex_15.hex_de.Thm_GlobalTheory_PtTie_PtTieF_base
import Theorems.hex_56.hex_45.Thm_GlobalTheory_PtTie_SecTieF_base
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_be.hex_9c.Thm_GlobalTheory_Published_HeckeTateFunctionalEquation_cm
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_0b.hex_1d.Thm_GlobalTheory_ReBase_acts_congr
import Theorems.hex_31.hex_a4.Thm_GlobalTheory_ReBase_exists_op
import Theorems.hex_c5.hex_dc.Thm_GlobalTheory_ReBase_real_maps_transport
import Theorems.hex_34.hex_77.Thm_GlobalTheory_ReBase_real_maps_unique
import Theorems.hex_23.hex_ae.Thm_GlobalTheory_ReBase_weil_arch_eq
import Theorems.hex_ed.hex_1d.Thm_GlobalTheory_SBRestrProd_coe_ne_zero
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_aa.hex_0f.Thm_GlobalTheory_SmGL_Placing_Moves_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_d7.hex_84.Thm_GlobalTheory_SplitIdele_det_ne_zero_herm
import Theorems.hex_c2.hex_67.Thm_GlobalTheory_SplitIdele_det_ne_zero_skew
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_a9.hex_8e.Thm_GlobalTheory_T_cartan_involution_systems_conj_archimedean_unitary
import Theorems.hex_1a.hex_37.Thm_GlobalTheory_T_skewHermitian_cartanInvolutionSystems_conjugate_archimedean
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_ad.hex_4c.Thm_GlobalTheory_VacShapeBd_det_ne_zero_skew
import Theorems.hex_9a.hex_9d.Thm_GroundTheory_Automorphic_IsSubquotient_trans
import Theorems.hex_29.hex_8a.Thm_GroundTheory_Automorphic_Parabolic_Refines_trans
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans
import Theorems.hex_1e.hex_2f.Thm_PI_SmithWork_Eqv_trans
import Theorems.hex_90.hex_37.Thm_PI_UnitaryGroupMassFormula_QmBorderFull_Four_triple
import Theorems.hex_64.hex_e0.Thm_PositivityTheory_KCo_Near_symm
import Theorems.hex_e4.hex_e1.Thm_PositivityTheory_KCo_Near_trans
import Theorems.hex_46.hex_e4.Thm_PositivityTheory_RgGu_NR_DerFin_base
import Theorems.hex_9b.hex_bc.Thm_PositivityTheory_ThKG_LocalRamifiedLeviRestriction_cm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_51.hex_95.Thm_ReciprocityTheory_L2DbarEstimates_Ck_db
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
noncomputable section
open GlobalTheory GlobalTheory.ReBase
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
  {B : Base F E} {a a' : ℕ} {G : Geo σ a a'} {X : Chars F E} {V : Spc F E a} {V' : Spc F E a'} {Z : Spc F E (a + a')}
variable {om : Rep σ G.V G.W} {om' : Rep σ G.V' G.W}
namespace GlobalTheory.ReBase
theorem _root_.solution (hP : _root_.GlobalTheory.FunPr.ThetaLocalInputs) (hK : ThetaIntegralsAgree) {Xa Xb : Chars F E} {R R₂ : RealMaps F a a'}
    {oa ob : Rep σ G.V G.W} {oa' ob' : Rep σ G.V' G.W} {Ra Rb Sa Sb : FinMaps F a a'} {ca cb da db : ℂ}
    (m1 : IsMatched B G Xa oa oa' R Ra) (m2 : IsMatched B G Xb ob ob' R Rb)
    (n1 : IsMatched B (reG G V V' Z) Xa oa oa' R₂ Sa) (n2 : IsMatched B (reG G V V' Z) Xb ob ob' R₂ Sb)
    (k1 : IsConst B G Xa oa oa' R Ra ca) (k2 : IsConst B G Xb ob ob' R Rb cb)
    (l1 : IsConst B (reG G V V' Z) Xa oa oa' R₂ Sa da) (l2 : IsConst B (reG G V V' Z) Xb ob ob' R₂ Sb db) :
    ∃ k : (AE F E)ˣ, da * cb = ((Xa.ν k / Xb.ν k : Circle) : ℂ) * (db * ca) := by
  have ta := m1.triple
  have tb := m2.triple
  have hB := ta.base
  obtain ⟨g, hg, eg⟩ := GlobalTheory.T.cartan_involution_systems_conj_archimedean_unitary F E σ B a _ _ G.V V hB ta.geo.hV n1.triple.geo.hV
  obtain ⟨g', hg', eg'⟩ := GlobalTheory.T.cartan_involution_systems_conj_archimedean_unitary F E σ B a' _ _ G.V' V' hB ta.geo.hV' n1.triple.geo.hV'
  obtain ⟨h, hh, eh⟩ := GlobalTheory.T.skewHermitian_cartanInvolutionSystems_conjugate_archimedean F E σ B (a + a') _ _ G.W Z hB ta.geo.hW n1.triple.geo.hW
  obtain ⟨T, hTc, hT1, hT2⟩ := exists_op hB.std ta.weil hg hh
  obtain ⟨T', hTc', hT1', hT2'⟩ := exists_op hB.std ta.weil' hg' hh
  have hR₃ := _root_.GlobalTheory.ReBase.real_maps_transport hP ta R₂ hg hg' hh eg eg' eh hT1 hT2 hT1' hT2' n1.triple n1.real
  obtain ⟨ψ₀, l₀, hl₀, hR, hR'⟩ := _root_.GlobalTheory.ReBase.real_maps_unique hP F E σ B a a' G Xa oa oa' R Ra m1 _ hR₃
  have eα : ∀ z : (AE F E)ˣ, At (evI F) ((z : AE F E) - 1) → Xa.α z = Xb.α z := fun z hz =>
    Circle.ext ((ta.chars.expα z hz).trans (tb.chars.expα z hz).symm)
  have eβ : ∀ z : (AE F E)ˣ, At (evI F) ((z : AE F E) - 1) → Xa.β z = Xb.β z := fun z hz =>
    Circle.ext ((ta.chars.expβ z hz).trans (tb.chars.expβ z hz).symm)
  have eV := fun g hg h hh => weil_arch_eq (g := g) (k := h) hB.cm hB.std ta.geo.hV.herm
    (GlobalTheory.FinUniq.det_ne_zero_herm ta.geo.hV) ta.geo.hW.skew (GlobalTheory.FinUniq.det_ne_zero_skew ta.geo.hW) eβ
    (fun z hz => by rw [MonoidHom.div_apply, MonoidHom.div_apply, eα z hz, eβ z hz]) ta.weil tb.weil hg hh
  have eV' := fun g hg h hh => weil_arch_eq (g := g) (k := h) hB.cm hB.std ta.geo.hV'.herm
    (GlobalTheory.FinUniq.det_ne_zero_herm ta.geo.hV') ta.geo.hW.skew (GlobalTheory.FinUniq.det_ne_zero_skew ta.geo.hW) eα
    (fun z hz => by rw [MonoidHom.div_apply, MonoidHom.div_apply, eα z hz, eβ z hz]) ta.weil' tb.weil' hg hh
  have hhi := GlobalTheory.MajTransport.uat_inv hh
  have ha := _root_.GlobalTheory.ReBase.rebase_constants_agree hP hK m1 n1 hg hg' hh eg eg' eh hTc hTc' hT1 hT2 hT1' hT2' hl₀ hR hR' k1 l1
  have hb := _root_.GlobalTheory.ReBase.rebase_constants_agree hP hK m2 n2 hg hg' hh eg eg' eh hTc hTc' (fun f => acts_congr (eV g hg h hh) (hT1 f))
    (fun f => acts_congr (eV _ (GlobalTheory.MajTransport.uat_inv hg) _ hhi) (hT2 f))
    (fun f => acts_congr (eV' g' hg' h hh) (hT1' f))
    (fun f => acts_congr (eV' _ (GlobalTheory.MajTransport.uat_inv hg') _ hhi) (hT2' f)) hl₀ hR hR' k2 l2
  refine ⟨kapId B G V V' Z, ?_⟩
  have h0 : (Xb.ν (kapId B G V V' Z) : ℂ) ≠ 0 := Circle.coe_ne_zero _
  rw [ha, hb, Circle.coe_div]
  field_simp
end GlobalTheory.ReBase
