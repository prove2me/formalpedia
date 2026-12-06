-- Prove2me | solution 1 for GlobalTheory.T.harmonicValue_translated_product_valuation_bound
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T18:16:44.58383+00:00
-- url     : https://prove2.me/submissions/2400ce09-6118-4d93-91f6-cb15a887cfd0

import Mathlib
import Definitions.hex_36.hex_53.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_HarmonicValueTranslatedProductValuationBound
import Definitions.hex_4f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_PlaceAdaptation_AdaptStd
import Definitions.hex_81.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_HarmonicValueTranslatedProductValuationBoundStatement
import Definitions.hex_e3.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_LinearIndependentOfIsExtension
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_dc.hex_d0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_CubicalStructures_CubicalPullBaseChangeSt
import Theorems.hex_74.hex_be.Thm_GlobalTheory_BoxExpansion_isoRel_of_val
import Theorems.hex_9b.hex_67.Thm_GlobalTheory_BoxExpansion_isoRel_val
import Theorems.hex_e9.hex_17.Thm_GlobalTheory_ClosedValuedField_exists_field_over_cdvr
import Theorems.hex_54.hex_f9.Thm_GlobalTheory_ConstFam_expandsAt_add
import Theorems.hex_e5.hex_6e.Thm_GlobalTheory_ConstFam_expandsAt_smul
import Theorems.hex_7a.hex_b1.Thm_GlobalTheory_ConstFam_resF_injective
import Theorems.hex_52.hex_bf.Thm_GlobalTheory_ExtDiv_main
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_FamBaseChange_main
import Theorems.hex_a6.hex_a1.Thm_GlobalTheory_FamFree_exists_fam_single
import Theorems.hex_95.hex_50.Thm_GlobalTheory_FieldBaseChange_expandsG_bijective
import Theorems.hex_e5.hex_26.Thm_GlobalTheory_Frames_FramedBaseChange_exists_frMap
import Theorems.hex_6a.hex_92.Thm_GlobalTheory_GeneratorFrame_exists_spanning
import Theorems.hex_ae.hex_59.Thm_GlobalTheory_GeneratorFrame_gs_isoMaps
import Theorems.hex_88.hex_23.Thm_GlobalTheory_GeneratorFrame_secLin_of_secScal
import Theorems.hex_3b.hex_e9.Thm_GlobalTheory_GeneratorNu_nuGe_of_thFrame
import Theorems.hex_07.hex_a2.Thm_GlobalTheory_GenericCross_endK_fst
import Theorems.hex_2c.hex_bb.Thm_GlobalTheory_GenericCross_endK_snd
import Theorems.hex_9b.hex_c9.Thm_GlobalTheory_GenericCross_gs_scal
import Theorems.hex_3c.hex_9f.Thm_GlobalTheory_GenericCross_isUnit_cst
import Theorems.hex_c6.hex_92.Thm_GlobalTheory_GenericGenerated_exists_secK_isUnit
import Theorems.hex_1f.hex_ad.Thm_GlobalTheory_GermDiv_cst_zero
import Theorems.hex_e4.hex_df.Thm_GlobalTheory_IndivisibleSection_exists_pull_val
import Theorems.hex_05.hex_7c.Thm_GlobalTheory_IndivisibleSection_exists_secBGenerates
import Theorems.hex_d3.hex_f2.Thm_GlobalTheory_IndivisibleSection_secIsMul_of_sval
import Theorems.hex_98.hex_eb.Thm_GlobalTheory_IndivisibleSection_sval_of_secIsMul
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_1f.hex_37.Thm_GlobalTheory_IntegralExpansion_main
import Theorems.hex_9e.hex_30.Thm_GlobalTheory_IntegralExpansionLocal_main
import Theorems.hex_a1.hex_0c.Thm_GlobalTheory_LevelOneIdeal_main
import Theorems.hex_7a.hex_8f.Thm_GlobalTheory_MixedCross_cross_pow
import Theorems.hex_4a.hex_e9.Thm_GlobalTheory_MixedCross_sec_eq_of_thick
import Theorems.hex_6e.hex_1a.Thm_GlobalTheory_NormPullExp_exists_transport
import Theorems.hex_c0.hex_ea.Thm_GlobalTheory_NormPullExp_final_alg
import Theorems.hex_8e.hex_33.Thm_GlobalTheory_NormPullExp_pgen_cast
import Theorems.hex_d8.hex_0e.Thm_GlobalTheory_NormPullExp_pmaps_cast
import Theorems.hex_87.hex_7e.Thm_GlobalTheory_NormPullExp_rig_val
import Theorems.hex_eb.hex_9c.Thm_GlobalTheory_NormPullExp_twist_val
import Theorems.hex_09.hex_76.Thm_GlobalTheory_PlaceInt_TermBound_nval_inv_pow_mul
import Theorems.hex_53.hex_15.Thm_GlobalTheory_PlaceInt_TermBound_totalDegree_of_rowDeg
import Theorems.hex_2f.hex_49.Thm_GlobalTheory_PlaceInt_zero_le_val_of_pow_eq_one
import Theorems.hex_56.hex_45.Thm_GlobalTheory_PtTie_SecTieF_base
import Theorems.hex_96.hex_4d.Thm_GlobalTheory_PtTie_exists_mulEquiv_ptTieF
import Theorems.hex_7a.hex_28.Thm_GlobalTheory_PullExpField_of_generic
import Theorems.hex_d3.hex_74.Thm_GlobalTheory_PullExpInt_main
import Theorems.hex_9f.hex_ca.Thm_GlobalTheory_PullExpansion_sval_eq_mul_of_id
import Theorems.hex_10.hex_da.Thm_GlobalTheory_PullExpansion_unitK_endK
import Theorems.hex_62.hex_52.Thm_GlobalTheory_PullExpansion_unitK_snd
import Theorems.hex_c3.hex_b0.Thm_GlobalTheory_PullIntegral_sval_of_secScal
import Theorems.hex_dd.hex_3b.Thm_GlobalTheory_PullLevelOne_eq_of_pow_four_five
import Theorems.hex_c4.hex_a4.Thm_GlobalTheory_PullLevelOne_exists_pull_pow
import Theorems.hex_3a.hex_c5.Thm_GlobalTheory_PullLin_exists_pull_linearMap
import Theorems.hex_c0.hex_19.Thm_GlobalTheory_ReachRegular_isNormPull_baseChange
import Theorems.hex_f4.hex_5f.Thm_GlobalTheory_ReachRegular_isSymAct_baseChange
import Theorems.hex_03.hex_91.Thm_GlobalTheory_SectionBaseChange_mem_nonzeroLocus
import Theorems.hex_01.hex_63.Thm_GlobalTheory_SectionRatio_ratio_glue
import Theorems.hex_1a.hex_07.Thm_GlobalTheory_SymActExpansion_exists_isos
import Theorems.hex_ec.hex_8c.Thm_GlobalTheory_SymActExpansion_isoCast_isGen
import Theorems.hex_b5.hex_a3.Thm_GlobalTheory_T_existsUnique_compatibleSection_expansion_integralFramedPoint
import Theorems.hex_2a.hex_f3.Thm_GlobalTheory_T_existsUnique_normalisedPullback_rational_norm
import Theorems.hex_b2.hex_4e.Thm_GlobalTheory_T_existsUnique_symmetricTranslate_oddLevel
import Theorems.hex_b7.hex_b8.Thm_GlobalTheory_T_expansion_integralSection_integral_noetherianLocal
import Theorems.hex_e6.hex_43.Thm_GlobalTheory_T_expansion_of_integral_section_is_integral
import Theorems.hex_26.hex_82.Thm_GlobalTheory_T_harmonicValue_integralPoint_eq_value_on_biextensionCopies
import Theorems.hex_4b.hex_4f.Thm_GlobalTheory_T_harmonic_value_chain_rule_normalized_pullback
import Theorems.hex_15.hex_99.Thm_GlobalTheory_T_integralChart_formalBiextension_gauge_bound
import Theorems.hex_69.hex_d8.Thm_GlobalTheory_T_isNormalisedPullbackSection_mul
import Theorems.hex_0f.hex_aa.Thm_GlobalTheory_T_normalisedPullback_commutes_symmetric_translations
import Theorems.hex_a4.hex_bf.Thm_GlobalTheory_T_regular_section_integral_germ_unique_scale
import Theorems.hex_a8.hex_f9.Thm_GlobalTheory_T_section_regular_on_model_of_nu_nonneg
import Theorems.hex_13.hex_17.Thm_GlobalTheory_T_symmetricTranslates_multiplication_pullback_description
import Theorems.hex_4e.hex_b7.Thm_GlobalTheory_T_value_at_unitSection_genericFibre
import Theorems.hex_f9.hex_90.Thm_GlobalTheory_ThetaFinOrd_exists_scalar
import Theorems.hex_33.hex_f1.Thm_GlobalTheory_ThetaFinOrd_finOrd_iff
import Theorems.hex_69.hex_0f.Thm_GlobalTheory_ThetaLocalDomain_vanish_of_terms_mem
import Theorems.hex_03.hex_44.Thm_GlobalTheory_ThetaNu_isUnit_of_generates
import Theorems.hex_47.hex_ad.Thm_GlobalTheory_ThetaSectionTest_exists_nonzero_closed
import Theorems.hex_46.hex_6d.Thm_GlobalTheory_ThetaUnit_exists_eq_smul
import Theorems.hex_85.hex_ea.Thm_GlobalTheory_ThetaUnit_exists_eq_smul_group
import Theorems.hex_73.hex_71.Thm_GlobalTheory_ThetaUnit_exists_group_pt
import Theorems.hex_01.hex_7b.Thm_GlobalTheory_ThetaUnit_exists_integral_term
import Theorems.hex_3f.hex_f0.Thm_GlobalTheory_ThetaUnit_exists_mem_nonzeroLocus
import Theorems.hex_67.hex_7c.Thm_GlobalTheory_ThetaUnit_isUnit_gs_iff
import Theorems.hex_e8.hex_d9.Thm_GlobalTheory_ThetaUnit_isUnit_of_nonzeroOnSpecial
import Theorems.hex_db.hex_42.Thm_GlobalTheory_ThetaUnit_isUnit_sval
import Theorems.hex_d5.hex_49.Thm_GlobalTheory_ThetaUnit_nonzeroOnSpecial_of_mem
import Theorems.hex_f2.hex_87.Thm_GlobalTheory_ThetaUnit_secIsMul_iff
import Theorems.hex_6e.hex_51.Thm_GlobalTheory_ThetaUnit_secScal_one_iff
import Theorems.hex_20.hex_ef.Thm_GlobalTheory_TranslMove_base_comm
import Theorems.hex_84.hex_8c.Thm_GlobalTheory_TranslMove_exists_good_pt
import Theorems.hex_aa.hex_f3.Thm_GlobalTheory_TranslMove_exists_symLift
import Theorems.hex_45.hex_e3.Thm_GlobalTheory_TranslMove_pt_pow_eq_one
import Theorems.hex_b2.hex_a4.Thm_GlobalTheory_VVRank_exists_isTwistPull
import Theorems.hex_d8.hex_fe.Thm_GlobalTheory_WeightDvd_dvd_on_group
import Theorems.hex_04.hex_2b.Thm_GlobalTheory_abelianSchemeLaws_all
import Theorems.hex_9a.hex_3b.Thm_GlobalTheory_expandsAt_sub
import Theorems.hex_1c.hex_9b.Thm_GlobalTheory_expansion_bijective_over_fields
import Theorems.hex_9e.hex_8e.Thm_GlobalTheory_firstFiveLaws
import Theorems.hex_9e.hex_5e.Thm_GlobalTheory_lawsFieldsSeparately
import Theorems.hex_95.hex_04.Thm_GlobalTheory_thetaGrp_act_iterate_eq_of_pow_eq_one
import Theorems.hex_f2.hex_06.Thm_GlobalTheory_twistBaseChange
import Theorems.hex_cb.hex_29.Thm_GlobalTheory_twisting_statements_of_laws
import Theorems.hex_4e.hex_65.Thm_GlobalTheory_unifPre_genericFibre_surjective_appTop_and_isIntegral
import Theorems.hex_b6.hex_98.Thm_P2M_GlobalTheory_FieldBaseChange_sec_ext__7d36e2669680
import Theorems.hex_d2.hex_d1.Thm_P2M_GlobalTheory_GeneratorFrame_gs_appLE__126f9094b09f
import Theorems.hex_c4.hex_2e.Thm_P2M_GlobalTheory_IndivisibleSection_cst_mul__48f436d796ba
import Theorems.hex_e9.hex_54.Thm_P2M_GlobalTheory_IndivisibleSection_cst_one__21ea7f0379b8
import Theorems.hex_db.hex_2d.Thm_P2M_GlobalTheory_PlaceInt_TermBound_nrm_mul__4f3d2e5be721
import Theorems.hex_80.hex_0a.Thm_P2M_GlobalTheory_PlaceInt_TermBound_nrm_natCast__8066695fbfa6
import Theorems.hex_95.hex_79.Thm_P2M_ReciprocityTheory_ChartRestriction_G_DVR_pullSecs_fe__2268c046654f
import Theorems.hex_da.hex_97.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_smul
import Theorems.hex_f3.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_DVR_QForm_exists_QVal
import Theorems.hex_9e.hex_02.Thm_ReciprocityTheory_ChartRestriction_G_DVR_SectionScalarValuation_secScal_of_sval
import Theorems.hex_f7.hex_82.Thm_ReciprocityTheory_ChartRestriction_G_DVR_exists_XB
import Theorems.hex_c2.hex_00.Thm_ReciprocityTheory_ChartRestriction_G_DVR_exists_pullAl
import Theorems.hex_7c.hex_c9.Thm_ReciprocityTheory_ChartRestriction_G_DVR_fstG_act
import Theorems.hex_72.hex_0c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_isSmul_iff
import Theorems.hex_f0.hex_e8.Thm_ReciprocityTheory_ChartRestriction_G_DVR_phiFun_of
import Theorems.hex_b1.hex_e6.Thm_ReciprocityTheory_ChartRestriction_G_DVR_pullGen_isGen
import Theorems.hex_3c.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_DVR_val_pow
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_c9.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_corr_of_val
import Theorems.hex_49.hex_87.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_cst_sub
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_13.hex_5a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_good
import Theorems.hex_f5.hex_a7.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_sec
import Theorems.hex_77.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_grpPullback_iso
import Theorems.hex_4d.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGen_iff
import Theorems.hex_58.hex_e5.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGrpPullback_of_iso
import Theorems.hex_ac.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGrpPullback_pullback
import Theorems.hex_4f.hex_2a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_maps_iff
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull
import Theorems.hex_ce.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_secRel_iff
import Theorems.hex_79.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_sec_ext_val
import Theorems.hex_7c.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_sval_of
import Theorems.hex_6f.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_sval_pullMulSec
import Theorems.hex_22.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_corr
import Theorems.hex_84.hex_65.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_of
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull
import Theorems.hex_9b.hex_33.Thm_ReciprocityTheory_ChartRestriction_G_H1_ClosedPointWeilPower_gen_local_linComb
import Theorems.hex_13.hex_87.Thm_ReciprocityTheory_ChartRestriction_G_H1_SectionArithmetic_sval_mulSec
import Theorems.hex_1a.hex_15.Thm_ReciprocityTheory_ChartRestriction_G_H1_SectionArithmetic_sval_powSec
import Theorems.hex_ad.hex_c8.Thm_ReciprocityTheory_ChartRestriction_G_H1_SectionArithmetic_sval_pullSec
import Theorems.hex_94.hex_a2.Thm_ReciprocityTheory_ChartRestriction_G_H1_finOrdExists_of_laws
import Theorems.hex_82.hex_69.Thm_ReciprocityTheory_ChartRestriction_G_Out_WeightPf_weightIndep
import Theorems.hex_fe.hex_86.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_exists_isPullSec
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.PtTie
open ReciprocityTheory.ChartRestriction.G.TB (dAct dLin)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.PlaceInt
namespace GlobalTheory.PlaceInt
theorem uu_eq_pull_reach : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (S : Type) [CommRing S] (x : Sp S ⟶ Xo.X) (N n' A Bn : ℕ) (α β : 𝓞 E), Odd N → (N : 𝓞 E) = β * α * n' → α * H.bar α = (A : 𝓞 E) → β * H.bar β = (Bn : 𝓞 E) → ∀ (s : SecN Xo x 1) (x₁ x₂ : (ptO Xo x ⟶ Xo.univ.t.G)) (F), x₁ ^ (N ^ 2) = 1 → x₂ ^ (N ^ 2) = 1 → (x₁ ≫ Xo.univ.t.act.act (α * β)) ^ (n' ^ 2) = 1 → (x₂ ≫ Xo.univ.t.act.act β) ^ (n' ^ 2 * A) = 1 → IsUUOver Xo.univ.t.G Xo.univ.t.PP N s x₁ x₂ F → N ^ 2 = n' ^ 2 * A * Bn ∧ ∃ hh : SecN Xo x (n' ^ 2 * A), Reach Xo s (n' ^ 2 * A) hh ∧ Pulls Xo β hh (sqN Xo N F) := by
  intro E _ _ _ H Dw l Xo S _ x N n' A Bn α β hodd hN hα hβ s x₁ x₂ F h₁ h₂ h₁' h₂' hUU
  have hαβ : (α * β) * H.bar (α * β) = ((A * Bn : ℕ) : 𝓞 E) := by
    rw [map_mul, Nat.cast_mul, ← hα, ← hβ]; ring
  have hn : (n' : 𝓞 E) * H.bar (n' : 𝓞 E) = ((n' ^ 2 : ℕ) : 𝓞 E) := by
    rw [map_natCast, Nat.cast_pow]; ring
  have hNN : (N : 𝓞 E) * H.bar (N : 𝓞 E) = ((N ^ 2 : ℕ) : 𝓞 E) := by
    rw [map_natCast, Nat.cast_pow]; ring
  have hN' : (n' : 𝓞 E) * (α * β) = (N : 𝓞 E) := by rw [hN]; ring
  have hsq : N ^ 2 = n' ^ 2 * A * Bn := by
    have h : ((N ^ 2 : ℕ) : 𝓞 E) = ((n' ^ 2 * A * Bn : ℕ) : 𝓞 E) := by
      rw [← hNN, ← hN', map_mul, mul_assoc (n' ^ 2), Nat.cast_mul (n' ^ 2), ← hn, ← hαβ]; ring
    exact_mod_cast h
  have hoN : Odd (N ^ 2) := hodd.pow
  have ho3 : Odd (n' ^ 2 * A * Bn) := hsq ▸ hoN
  have ho2 : Odd (n' ^ 2 * A) := (Nat.odd_mul.1 ho3).1
  have ho1 : Odd (n' ^ 2) := (Nat.odd_mul.1 ho2).1
  have hoA : Odd A := (Nat.odd_mul.1 ho2).2
  have hlev : n' ^ 2 = 1 ∨ 4 ≤ n' ^ 2 := by
    rcases n' with _ | _ | m
    · simp at ho1
    · left; rfl
    · right; exact Nat.pow_le_pow_left (n := 2) (by omega) 2
  refine ⟨hsq, ?_⟩
  obtain ⟨F₀, F₁, hF₀, hF₁, hF₂⟩ := ((GlobalTheory.T.symmetricTranslates_multiplication_pullback_description E H Dw l Xo S x N hodd s).1 x₁ x₂ F h₁ h₂).1 hUU
  obtain ⟨G₀, hG₀, -⟩ := GlobalTheory.T.existsUnique_normalisedPullback_rational_norm E H Dw l Xo S x (n' : 𝓞 E) (n' ^ 2) 1 (n' ^ 2) hn (Nat.one_mul _).symm s
  obtain ⟨G₁, hG₁, -⟩ := (GlobalTheory.T.existsUnique_symmetricTranslate_oddLevel E H Dw l Xo S x (n' ^ 2) ho1 _ h₁' G₀).1
  obtain ⟨K₁, hK₁, -⟩ := GlobalTheory.T.existsUnique_normalisedPullback_rational_norm E H Dw l Xo S x α A (n' ^ 2) (n' ^ 2 * A) hα rfl G₁
  obtain ⟨hh, hhh, -⟩ := (GlobalTheory.T.existsUnique_symmetricTranslate_oddLevel E H Dw l Xo S x (n' ^ 2 * A) ho2 _ h₂' K₁).1
  refine ⟨hh, ?_, ?_⟩
  · refine Reach.move _ _ K₁ hh (Reach.pull (n' ^ 2) A _ α G₁ K₁ ?_ hlev hoA hα rfl hK₁) hhh
    refine Reach.move _ _ G₀ G₁ ?_ hG₁
    exact Reach.pull 1 (n' ^ 2) _ _ s G₀ Reach.base (Or.inl rfl) ho1 hn (Nat.one_mul _).symm hG₀
  · have hsq' : N ^ 2 = n' ^ 2 * (A * Bn) := by rw [hsq, Nat.mul_assoc]
    obtain ⟨P, hP, -⟩ := GlobalTheory.T.existsUnique_normalisedPullback_rational_norm E H Dw l Xo S x (α * β) (A * Bn) (n' ^ 2) (N ^ 2) hαβ hsq' G₀
    obtain ⟨Q, hQ, -⟩ := GlobalTheory.T.existsUnique_normalisedPullback_rational_norm E H Dw l Xo S x β Bn (n' ^ 2 * A) (N ^ 2) hβ hsq K₁
    obtain ⟨R, hR, -⟩ := GlobalTheory.T.existsUnique_normalisedPullback_rational_norm E H Dw l Xo S x β Bn (n' ^ 2 * A) (N ^ 2) hβ hsq hh
    have hPN : Pulls Xo (N : 𝓞 E) s P := hN' ▸ GlobalTheory.T.isNormalisedPullbackSection_mul E H Dw l Xo S x _ _ _ _ _ s G₀ P hG₀ hP
    have hPF : P = F₀ :=
      (GlobalTheory.T.existsUnique_normalisedPullback_rational_norm E H Dw l Xo S x (N : 𝓞 E) (N ^ 2) 1 (N ^ 2) hNN (Nat.one_mul _).symm s).unique hPN hF₀
    have hQ' : Pulls Xo (α * β) G₁ Q := GlobalTheory.T.isNormalisedPullbackSection_mul E H Dw l Xo S x _ _ _ _ _ G₁ K₁ Q hK₁ hQ
    have hm₁ : Moves Xo x₁ P Q :=
      GlobalTheory.T.normalisedPullback_commutes_symmetric_translations E H Dw l Xo S x (α * β) (A * Bn) _ _ hαβ hsq' hoN _ x₁ rfl h₁ G₀ G₁ P Q hG₁ hP hQ'
    have hQF : Q = F₁ := (GlobalTheory.T.existsUnique_symmetricTranslate_oddLevel E H Dw l Xo S x (N ^ 2) hoN x₁ h₁ F₀).1.unique (hPF ▸ hm₁) hF₁
    have hm₂ : Moves Xo x₂ Q R :=
      GlobalTheory.T.normalisedPullback_commutes_symmetric_translations E H Dw l Xo S x β Bn _ _ hβ hsq hoN _ x₂ rfl h₂ K₁ hh Q R hhh hQ hR
    have hRF : R = sqN Xo N F := (GlobalTheory.T.existsUnique_symmetricTranslate_oddLevel E H Dw l Xo S x (N ^ 2) hoN x₂ h₂ F₁).1.unique (hQF ▸ hm₂) hF₂
    exact hRF ▸ hR
end GlobalTheory.PlaceInt
end
section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.PtTie
open ReciprocityTheory.ChartRestriction.G.TB (dAct dLin)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.PlaceInt
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.mixed_translate_pullback_eq_reached_section : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (S : Type) [CommRing S] (x : Sp S ⟶ Xo.X) (N n' A Bn : ℕ) (α β : 𝓞 E), Odd N → (N : 𝓞 E) = β * α * n' → α * H.bar α = (A : 𝓞 E) → β * H.bar β = (Bn : 𝓞 E) → ∀ (s : SecN Xo x 1) (x₁ x₂ : (ptO Xo x ⟶ Xo.univ.t.G)) (F), x₁ ^ (N ^ 2) = 1 → x₂ ^ (N ^ 2) = 1 → (x₁ ≫ Xo.univ.t.act.act (α * β)) ^ (n' ^ 2) = 1 → (x₂ ≫ Xo.univ.t.act.act β) ^ (n' ^ 2 * A) = 1 → IsUUOver Xo.univ.t.G Xo.univ.t.PP N s x₁ x₂ F → N ^ 2 = n' ^ 2 * A * Bn ∧ ∃ hh : SecN Xo x (n' ^ 2 * A), Reach Xo s (n' ^ 2 * A) hh ∧ Pulls Xo β hh (sqN Xo N F) := by
  first | exact @GlobalTheory.PlaceInt.uu_eq_pull_reach | exact GlobalTheory.PlaceInt.uu_eq_pull_reach | (intros; apply GlobalTheory.PlaceInt.uu_eq_pull_reach <;> assumption)
end
section
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open scoped CategoryTheory.Obj
namespace GlobalTheory.ThetaLocalDomain
open GlobalTheory.IndivisibleSection
theorem secBGenerates_of_isUnit {R : Type} [CommRing R] [IsDomain R] {I : Ideal R} {D : DegData R I} {k : ℕ}
    {α : D.toPre.X} {b g : D.toPre.SecB k α} (hb : SecBGenerates (D := D) k α b) {a₀ : R} (hu : IsUnit a₀)
    (ha₀ : SecIsMul D.toPre.P.A.hom a₀ g b) : SecBGenerates (D := D) k α g := by
  have hL := D.toPre.P.isLB
  have tr : ∀ {a c : R} {s t w : D.toPre.SecB k α}, SecIsMul D.toPre.P.A.hom a s t →
      SecIsMul D.toPre.P.A.hom c t w → SecIsMul D.toPre.P.A.hom (a * c) s w := fun h h' =>
    secIsMul_of_sval hL fun y J hJ => by
      rw [sval_of_secIsMul h _ y hJ, sval_of_secIsMul h' _ y hJ, Category.id_comp, cst_mul', _root_.mul_assoc]
  obtain ⟨u, rfl⟩ := hu
  have hinv : SecIsMul D.toPre.P.A.hom (↑u⁻¹ : R) b g := secIsMul_of_sval hL fun y J hJ => by
    rw [sval_of_secIsMul ha₀ _ y hJ, Category.id_comp, ← _root_.mul_assoc, ← cst_mul', Units.inv_mul, cst_one',
      _root_.one_mul]
  intro s
  obtain ⟨a, ha, hau⟩ := hb s
  refine ⟨a * ↑u⁻¹, tr ha hinv, fun a' ha' => ?_⟩
  rw [← hau _ (tr ha' ha₀), Units.mul_inv_cancel_right]
end GlobalTheory.ThetaLocalDomain
end
end
section
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open scoped CategoryTheory.Obj
namespace GlobalTheory.ThetaLocalDomain
open GlobalTheory.IndivisibleSection
theorem main : Laws → ∀ (R : Type) [CommRing R] [IsDomain R] [IsLocalRing R] [IsNoetherianRing R] (I : Ideal R), I ≤ maximalIdeal R → ∀ (D : DegData R I) (A : PolAV (Spec (CommRingCat.of (FractionRing R)))) (G : Over (Spec (CommRingCat.of R))) [GrpObj G] [IsCommMonObj G] (U : Unif I D A G) (s : H0 U.LG.L 1), NonzeroOnSpecial U s → IsTheta U s := by
  intro hLaws R _ _ _ _ I hI D A G _ _ U s hs
  obtain ⟨sK, hsK⟩ := exists_pull_val U.LG.isLB s (pullback.fst G.hom (jK R))
    (φ' := fun _ : Fin 1 => pullback.fst G.hom (jK R)) (ε' := fun _ => ((1 : ℕ) : ℤ))
    (fun U _ h => by simp only [Category.comp_id])
  obtain ⟨E, hE, -⟩ := (U.expand 1 le_rfl).1 sK
  obtain ⟨g, hg, hgE⟩ := GlobalTheory.T.expansion_integralSection_integral_noetherianLocal R I hI D A G U.toUnifPre 1 s sK
    (SectionScalarValuation.secScal_of_sval U.LG.isLB fun y J hJ => (hsK _ _ y J hJ).symm) E hE
  obtain ⟨b, hb⟩ := exists_secBGenerates hLaws.secBaseChange R I D
  obtain ⟨a, ha, -⟩ := hb (g 0)
  have hu : IsUnit a := by
    by_contra hn
    obtain ⟨j, hj⟩ := hs
    refine hj (vanish_of_terms_mem hI U.toUnifPre 0 1 s g (hg 0) (fun α => ?_) j)
    rw [zero_add, pow_one]
    by_cases hα : α = 0
    · subst hα
      exact ⟨a, hn, b, ha⟩
    · obtain ⟨c, hc, g', hg'⟩ := GlobalTheory.LevelOneIdeal.main hLaws.globalFns R I D E g hgE α hα
      exact ⟨c, hI hc, g', hg'⟩
  exact fun e => ⟨g, hg e, secBGenerates_of_isUnit hb hu ha⟩
end GlobalTheory.ThetaLocalDomain
end
end
section
noncomputable section
namespace ReciprocityTheory.ChartRestriction.G.Geo.Tor
open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G.Semi
variable {X Y Y' Z : Scheme.{0}}
variable (L : LB X)
variable {L} {K K' : Type} [Fintype K] [Fintype K']
end ReciprocityTheory.ChartRestriction.G.Geo.Tor
end
end
section
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open scoped CategoryTheory.Obj
namespace GlobalTheory.ThetaSectionTest
open GlobalTheory.FieldBaseChange GlobalTheory.ConstFam GlobalTheory.IndivisibleSection GlobalTheory.ThetaUnit
variable {R : Type} [CommRing R] [IsDomain R] [IsLocalRing R] {I : Ideal R} {D : DegData R I}
  {A : PolAV (Spec (CommRingCat.of (FractionRing R)))} {G : Over (Spec (CommRingCat.of R))} [GrpObj G]
  [IsCommMonObj G]
theorem nonzero_and_spans (hG : GlobalFnsSt) (hS : SecBaseChangeSt) [IsNoetherianRing R] (hI : I ≤ maximalIdeal R)
    (U : Unif I D A G) {ϑ : H0 U.LG.L 1} (hϑ : IsTheta U ϑ) :
    (∃ g, G.hom g = closedPoint R ∧ g ∈ nonzeroLocus ϑ) ∧ ∀ σ : H0 U.LG.L 1, ∃ b : R, SecIsMul G.hom b σ ϑ := by
  obtain ⟨sK, hsK⟩ := exists_pull_val U.LG.isLB ϑ (pullback.fst G.hom (jK R))
    (φ' := fun _ : Fin 1 => pullback.fst G.hom (jK R)) (ε' := fun _ => ((1 : ℕ) : ℤ))
    (fun U _ h => by simp only [Category.comp_id])
  obtain ⟨E, hE, -⟩ := (U.expand 1 le_rfl).1 sK
  obtain ⟨g, hg, hgE⟩ := IntegralExpansionLocal.main R I hI D A G U.toUnifPre 1 ϑ sK
    (SectionScalarValuation.secScal_of_sval U.LG.isLB fun y J hJ => (hsK _ _ y J hJ).symm) E hE
  obtain ⟨f, hf, hgen⟩ := hϑ 0
  obtain ⟨th, x, hx, hn⟩ := exists_nonzero_closed hS D.toPre
  obtain ⟨y, rfl⟩ := exists_group_pt hI U.toUnifPre 0 x hx
  obtain ⟨J, hJ⟩ := exists_good' D.toPre.P.isLB y
  obtain ⟨c, hc, -⟩ := hgen th
  have hfu : IsUnit (sval (f 0) (pGl U.toUnifPre 0) y J) := by
    have := isUnit_sval th _ y hn hJ
    rw [sval_of_secIsMul hc _ y hJ] at this
    exact isUnit_of_mul_isUnit_right this
  obtain ⟨a, ha, -⟩ := hgen (g 0)
  let g' : ∀ α, SecBMod D.toPre 1 α := g
  let f' : ∀ α, SecBMod D.toPre 1 α := f
  let θ : SecOver G.hom (LB.LinComb U.LG.L (K := Fin 1) (fun _ => 𝟙 G.left) (fun _ => ((1 : ℕ) : ℤ))) := ϑ
  have hE₀ := expandsAt_add U.toUnifPre (σ := θ) (f := g') (hg 0) (expandsAt_smul U.toUnifPre (-1 : R) (σ := θ) (f := f') hf)
  have h₁ := WeightDvd.dvd_on_group U.toUnifPre 0 1 0 _ θ _ ((secIsMul_iff _ _ _ _).2
    (by rw [neg_one_smul, add_neg_cancel, zero_smul])) hE₀ 0 y J hJ
  have h₂ : (g' + (-1 : R) • f') 0 = (a - 1) • f' 0 := by
    rw [Pi.add_apply, Pi.smul_apply, sub_smul, sub_eq_add_neg, neg_smul, ← (secIsMul_iff _ _ (g' 0) (f' 0)).1 ha]
  rw [h₂, GermDiv.cst_zero, zero_dvd_iff, sval_of_secIsMul ((secIsMul_iff _ _ _ _).2 rfl) _ y hJ,
    hfu.mul_left_eq_zero, cst_sub, cst_one', sub_eq_zero] at h₁
  have hgu : IsUnit (sval (g 0) (pGl U.toUnifPre 0) y J) := by
    rw [sval_of_secIsMul ha _ y hJ, h₁, _root_.one_mul]; exact hfu
  have h0 : ∃ x, D.toPre.P.A.hom x = closedPoint R ∧ x ∈ nonzeroLocus (g 0) :=
    ⟨_, hx, (SectionBaseChange.mem_nonzeroLocus _ _).2 ⟨_, hJ.mem _ _, (isUnit_gs_iff _ y _ (hJ.mem _ _) _).1 hgu⟩⟩
  refine ⟨exists_mem_nonzeroLocus hI U.toUnifPre (hg 0) h0 (LevelOneIdeal.main hG R I D E g hgE), fun σ => ?_⟩
  obtain ⟨b, hb⟩ := exists_eq_smul_group hG hI U (σ := θ) (f := g') hg
    (fun α => (secScal_one_iff D.toPre E α _).1 (hgE α)) (exists_eq_smul hS D.toPre _ h0) σ
  exact ⟨b, (secIsMul_iff _ _ _ _).2 hb⟩
end GlobalTheory.ThetaSectionTest
end
end
section
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open scoped CategoryTheory.Obj
namespace GlobalTheory.ThetaSectionTest
open GlobalTheory.FieldBaseChange GlobalTheory.ConstFam GlobalTheory.IndivisibleSection GlobalTheory.ThetaUnit
variable {R : Type} [CommRing R] [IsDomain R] [IsLocalRing R] {I : Ideal R} {D : DegData R I}
  {A : PolAV (Spec (CommRingCat.of (FractionRing R)))} {G : Over (Spec (CommRingCat.of R))} [GrpObj G]
  [IsCommMonObj G]
theorem exists_isTheta_of_dvr (hLaws : Laws) (V : Type) [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    (D : DegData V (maximalIdeal V)) (A : PolAV (Spec (CommRingCat.of (FractionRing V))))
    (G : Over (Spec (CommRingCat.of V))) [GrpObj G] [IsCommMonObj G] (U : Unif (maximalIdeal V) D A G) :
    ∃ ϑ : H0 U.LG.L 1, IsTheta U ϑ ∧ ∀ s : H0 U.LG.L 1, ∃ b : V, SecIsMul G.hom b s ϑ := by
  have hG := hLaws.globalFns
  obtain ⟨th, hth⟩ := exists_nonzero_closed hLaws.secBaseChange D.toPre
  obtain ⟨Φ, hΦ, -⟩ := FamFree.exists_fam_single (F := FractionRing V) hG D.tau_bimult le_rfl 0
    (resF D.toPre (FractionRing V) 1 0 th)
  have h₀ := (secScal_one_iff D.toPre Φ 0 th).2 hΦ.symm
  have ex : ∀ α, ∃ g : D.toPre.SecB 1 α, GeneratorPullback.SecScal D.toPre.P.L (DegPre.famφ D.toPre (FractionRing V) α)
      (DegPre.famε 1) (Φ.s α) (D.toPre.famφB α) (DegPre.famε 1) g (DegPre.prB D.toPre (FractionRing V)).left 1 :=
    fun α => by
      by_cases hα : α = 0
      · subst hα
        exact ⟨th, h₀⟩
      · obtain ⟨a, -, g, g', -, h₂⟩ := exists_integral_term hG D Φ th h₀ α hα
        exact ⟨g, h₂⟩
  choose fam hfam using ex
  obtain rfl : fam 0 = th := resF_injective D.toPre (FractionRing V) 1 0
    (((secScal_one_iff D.toPre Φ 0 _).1 (hfam 0)).trans hΦ)
  obtain ⟨σ, hσ⟩ := IntegralExpansion.main hLaws V D A G U 1 le_rfl Φ fam hfam
  obtain ⟨g, hg, hn⟩ := exists_mem_nonzeroLocus le_rfl U.toUnifPre (hσ 0) hth
    (LevelOneIdeal.main hG V _ D Φ fam hfam)
  have h := ThetaLocalDomain.main hLaws V _ le_rfl D A G U σ (nonzeroOnSpecial_of_mem U σ g hg hn)
  exact ⟨σ, h, (nonzero_and_spans hG hLaws.secBaseChange le_rfl U h).2⟩
end GlobalTheory.ThetaSectionTest
end
end
section
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open scoped CategoryTheory.Obj
namespace GlobalTheory.ThetaSectionTest
open GlobalTheory.FieldBaseChange GlobalTheory.ConstFam GlobalTheory.IndivisibleSection GlobalTheory.ThetaUnit
variable {R : Type} [CommRing R] [IsDomain R] [IsLocalRing R] {I : Ideal R} {D : DegData R I}
  {A : PolAV (Spec (CommRingCat.of (FractionRing R)))} {G : Over (Spec (CommRingCat.of R))} [GrpObj G]
  [IsCommMonObj G]
theorem unit_mul_iff_nonzero (hG : GlobalFnsSt) (hS : SecBaseChangeSt) [IsNoetherianRing R] (hI : I ≤ maximalIdeal R)
    (U : Unif I D A G) {ϑ : H0 U.LG.L 1} (hϑ : IsTheta U ϑ) (σ : H0 U.LG.L 1) :
    (∃ u : Rˣ, SecIsMul G.hom (u : R) σ ϑ) ↔ NonzeroOnSpecial U σ := by
  obtain ⟨⟨g, hg, hn⟩, hsp⟩ := nonzero_and_spans hG hS hI U hϑ
  constructor
  · rintro ⟨u, hu⟩
    obtain ⟨J, hJ⟩ := exists_good' U.LG.isLB g
    have e := sval_of_secIsMul hu (𝟙 _) g hJ
    have hc : IsUnit (cst (𝟙 _ ≫ G.hom) g u.val) :=
      IsUnit.of_mul_eq_one (cst (𝟙 _ ≫ G.hom) g u⁻¹.val) (by rw [← cst_mul', u.mul_inv, cst_one'])
    exact nonzeroOnSpecial_of_mem U σ g hg ((SectionBaseChange.mem_nonzeroLocus σ _).2 ⟨_, hJ.mem _ (𝟙 _),
      (e ▸ hc.mul (isUnit_sval ϑ (𝟙 _) g hn hJ) : IsUnit (sval σ _ g J))⟩)
  · intro h
    obtain ⟨b, hb⟩ := hsp σ
    obtain ⟨u, rfl⟩ := isUnit_of_nonzeroOnSpecial U hb h
    exact ⟨u, hb⟩
end GlobalTheory.ThetaSectionTest
end
end
section
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open scoped CategoryTheory.Obj
namespace GlobalTheory.ThetaSectionTest
open GlobalTheory.FieldBaseChange GlobalTheory.ConstFam GlobalTheory.IndivisibleSection GlobalTheory.ThetaUnit
variable {R : Type} [CommRing R] [IsDomain R] [IsLocalRing R] {I : Ideal R} {D : DegData R I}
  {A : PolAV (Spec (CommRingCat.of (FractionRing R)))} {G : Over (Spec (CommRingCat.of R))} [GrpObj G]
  [IsCommMonObj G]
theorem spans_iff_nonzero (hG : GlobalFnsSt) (hS : SecBaseChangeSt) [IsNoetherianRing R] (hI : I ≤ maximalIdeal R)
    (U : Unif I D A G) {ϑ : H0 U.LG.L 1} (hϑ : IsTheta U ϑ) (σ : H0 U.LG.L 1) :
    (∀ s : H0 U.LG.L 1, ∃ b : R, SecIsMul G.hom b s σ) ↔ NonzeroOnSpecial U σ := by
  have h₁ : NonzeroOnSpecial U ϑ := (unit_mul_iff_nonzero hG hS hI U hϑ ϑ).1
    ⟨1, (secIsMul_iff _ _ _ _).2 (one_smul R _).symm⟩
  obtain ⟨-, hsp⟩ := nonzero_and_spans hG hS hI U hϑ
  constructor
  · intro h
    obtain ⟨b, hb⟩ := h ϑ
    obtain ⟨c, hc⟩ := hsp σ
    have hu := isUnit_of_nonzeroOnSpecial U (IntegralExpansion.SecIsMul.comp hb hc) h₁
    obtain ⟨u, rfl⟩ := isUnit_of_mul_isUnit_right hu
    exact (unit_mul_iff_nonzero hG hS hI U hϑ σ).1 ⟨u, hc⟩
  · intro h s
    obtain ⟨u, hu⟩ := (unit_mul_iff_nonzero hG hS hI U hϑ σ).2 h
    obtain ⟨b, hb⟩ := hsp s
    refine ⟨b * u⁻¹.val, (secIsMul_iff _ _ _ _).2 ?_⟩
    refine ((secIsMul_iff _ _ _ _).1 hb).trans (Eq.symm ?_)
    refine (congrArg _ ((secIsMul_iff _ _ _ _).1 hu)).trans ((smul_smul _ _ _).trans ?_)
    rw [Units.inv_mul_cancel_right]
end GlobalTheory.ThetaSectionTest
end
end
section
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.DVR.QForm Formalism.MainNotions.ModuliIntegralCharts.H1 Formalism.MainNotions.ModuliIntegralCharts.H1.ExpBijectiveUniformisation Formalism.MainNotions.ModuliIntegralCharts.H1.GSt
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.PowGerm GlobalTheory.PtTie
open ReciprocityTheory.ChartRestriction.G.TB (colM dAct)
namespace GlobalTheory.GeneratorFrame
theorem thFrame_of_spanning (hL : Laws) {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] {ϖ : V}
    (hϖ : Irreducible ϖ) {D : DegData V (maximalIdeal V)} {A : PolAV (Spec (CommRingCat.of (FractionRing V)))}
    {G : Over (Spec (CommRingCat.of V))} [GrpObj G] [IsCommMonObj G] (U : Unif (maximalIdeal V) D A G)
    (ϑ : H0 U.LG.L 1) (hsp : ∀ s : H0 U.LG.L 1, ∃ b : V, SecIsMul G.hom b s ϑ)
    (F : Type) [Field F] [Algebra (FractionRing V) F] (σ : U.toUnifPre.SecGF F 1)
    (hσ : GeneratorPullback.SecScal U.LG.L (fun _ : Fin 1 => UnifPre.gFK (R := V) (G := G) F) (fun _ => ((1 : ℕ) : ℤ)) σ
      (fun _ : Fin 1 => 𝟙 G.left) (fun _ => ((1 : ℕ) : ℤ)) ϑ (UnifPre.gFK (R := V) (G := G) F) 1)
    (θ : Fam D.toPre F 1) (hθ : U.toUnifPre.ExpandsG F 1 σ θ) : ThFrame D ϖ F θ := by
  obtain ⟨ϑ₀, h₀, -⟩ := ThetaSectionTest.exists_isTheta_of_dvr hL V D A G U
  have hϑ : IsTheta U ϑ := ThetaLocalDomain.main hL V _ le_rfl D A G U ϑ
    ((ThetaSectionTest.spans_iff_nonzero hL.globalFns hL.secBaseChange le_rfl U h₀ ϑ).1 hsp)
  obtain ⟨sK, hsK⟩ := IndivisibleSection.exists_pull_val U.LG.isLB ϑ (pullback.fst G.hom (jK V))
    (φ' := fun _ : Fin 1 => pullback.fst G.hom (jK V)) (ε' := fun _ => ((1 : ℕ) : ℤ))
    (fun U _ h => by simp only [Category.comp_id])
  obtain ⟨E, hE, -⟩ := (U.expand 1 le_rfl).1 sK
  obtain ⟨g, hgE, hg⟩ := GlobalTheory.T.expansion_of_integral_section_is_integral V ϖ hϖ D A G U.toUnifPre 1 ϑ sK
    (SectionScalarValuation.secScal_of_sval U.LG.isLB fun y J hJ => (hsK _ _ y J hJ).symm) E hE
  obtain ⟨θ', hθ'⟩ := FamBaseChange.main hL.globalFns V (maximalIdeal V) D 1 E g hg F
  have hx : U.toUnifPre.ExpandsG F 1 σ θ' := ⟨1, fun _ => 1, fun _ => ϑ, fun _ => g, fun _ e => hgE e,
    secLin_of_secScal _ hσ, fun α => secLin_of_secScal _ (hθ' α)⟩
  obtain rfl : θ = θ' :=
    ((FieldBaseChange.expandsG_bijective U.toUnifPre F hL.globalFns le_rfl (U.expand 1 le_rfl)).1 σ).unique hθ hx
  refine ⟨g 0, θ.s 0, hθ' 0, fun _ => rfl, ?_⟩
  rintro ⟨g', hg''⟩
  have hg' : SecIsMul D.toPre.P.A.hom ϖ (g 0) g' := hg''
  obtain ⟨f, hfE, hf⟩ := hϑ 0
  have hd := GlobalTheory.expandsAt_sub V _ D A G U.toUnifPre 0 1 ϑ ϑ SecOps.secZero f g
    (fun α => SecOps.secAdd (f α) (SecOps.secNeg (g α))) (fun j => (sub_self _).symm)
    (fun α j => (sub_eq_add_neg _ _).symm) hfE (hgE 0)
  obtain ⟨h, hh⟩ := (GlobalTheory.ExtDiv.main V ϖ hϖ D A G U.toUnifPre 0 1 0 _).1
    (WeightPf.weightIndep V _ D A G U.toUnifPre 0 1 _ _ (fun j => map_zero _) hd 0)
  rw [zero_add, pow_one] at hh
  refine hϖ.not_isUnit (ThetaNu.isUnit_of_generates (t := SecOps.secAdd h g') hf fun j => ?_)
  have e₁ : (f 0).f j + - (g 0).f j = _ := hh j
  have e₂ := hg' j
  show _ = _ * (h.f j + g'.f j)
  rw [mul_add, ← e₁, ← e₂, neg_add_cancel_right]
end GlobalTheory.GeneratorFrame
end
end
section
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.DVR.QForm Formalism.MainNotions.ModuliIntegralCharts.H1 Formalism.MainNotions.ModuliIntegralCharts.H1.ExpBijectiveUniformisation Formalism.MainNotions.ModuliIntegralCharts.H1.GSt
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.PowGerm GlobalTheory.PtTie
open ReciprocityTheory.ChartRestriction.G.TB (colM dAct)
namespace GlobalTheory.GeneratorFrame
theorem main : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l), letI := H.starRing; ∀ (T : CDVR) (io : c.F →+* T.Fr) (y : letI := io.toAlgebra; FrPt Xo c T.Fr) (I : IntData Xo c T io y) (P : PELUnif (maximalIdeal T.V) I.G) (ϖ : T.V), Irreducible ϖ → ∀ (F : Type) [Field F] [Algebra T.Fr F], letI := io.toAlgebra; letI : Algebra c.F F := ((algebraMap T.Fr F).comp io).toAlgebra; ∀ (φ : T.Fr →ₐ[c.F] F), φ.toRingHom = algebraMap T.Fr F → ∀ (yF : FrPt Xo c F), FrMap φ y yF → ∀ (σ : P.U.toUnifPre.SecGF F 1) (θ : Fam P.D.toPre F 1), SecTieF I P F yF.x 1 σ yF.s → P.U.toUnifPre.ExpandsG F 1 σ θ → ThFrame P.D ϖ F θ := by
  intro E _ _ _ H Dw l Xo c T io y I P ϖ hϖ F _ _ φ hφ yF hy σ θ ht hθ
  let _ := io.toAlgebra
  let _ : Algebra c.F F := ((algebraMap T.Fr F).comp io).toAlgebra
  obtain ⟨hx, -, pm, hp₁, hp₂, hpm⟩ := hy
  rw [hφ] at hx hp₂
  obtain ⟨ϑ, hsp, hϑ⟩ := exists_spanning I.G.G.hom (congrArg RigLB.L P.bundle).symm I.θ
    (fun s => (I.θgen s).exists) I.m2.φ I.w2 I.σ I.θ2 I.maps2 I.pull
  refine thFrame_of_spanning GlobalTheory.firstFiveLaws.1 hϖ P.U ϑ hsp F σ
    (SectionScalarValuation.secScal_of_sval P.U.LG.isLB fun z J₂ hJ₂ => ?_) θ hθ
  let a : (UnifPre.GF (R := T.V) (G := I.G.G) F).left ⟶ Sp F :=
    (fst (TFK (R := T.V) F) ((Over.pullback (jK T.V)).obj I.G.G)).left
  have w : UnifPre.gFK (R := T.V) (G := I.G.G) F ≫ I.G.G.hom =
      (a ≫ spMap (algebraMap T.Fr F)) ≫ spMap (algebraMap T.V T.Fr) := by
    have e₁ : (snd (TFK (R := T.V) F) ((Over.pullback (jK T.V)).obj I.G.G)).left ≫ pullback.snd I.G.G.hom (jK T.V) =
        a ≫ spMap (algebraMap T.Fr F) :=
      (Over.w (snd (TFK (R := T.V) F) ((Over.pullback (jK T.V)).obj I.G.G))).trans
        (Over.w (fst (TFK (R := T.V) F) ((Over.pullback (jK T.V)).obj I.G.G))).symm
    rw [← e₁]
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) pullback.condition).trans (Category.assoc _ _ _).symm)
  obtain ⟨r, hr₁, hr₂⟩ : ∃ r : (UnifPre.GF (R := T.V) (G := I.G.G) F).left ⟶ I.t'.G.left,
      r ≫ I.m2.φ = UnifPre.gFK (R := T.V) (G := I.G.G) F ∧ r ≫ I.t'.G.hom = a ≫ spMap (algebraMap T.Fr F) :=
    ⟨I.m2.cart.1.lift _ _ w, I.m2.cart.1.lift_fst _ _ w, I.m2.cart.1.lift_snd _ _ w⟩
  have w₁ : I.m1.φ ≫ Xo.univ.t.G.hom = I.t'.G.hom ≫ y.x := I.m1.cart.1.w
  obtain ⟨g, hg₁, hg₂⟩ : ∃ g : I.t'.G.left ⟶ Gx y.x, g ≫ (snd (Over.mk y.x) Xo.univ.t.G).left = I.m1.φ ∧
      g ≫ (fst (Over.mk y.x) Xo.univ.t.G).left = I.t'.G.hom :=
    ⟨pullback.lift (f := y.x) (g := Xo.univ.t.G.hom) _ _ w₁.symm, pullback.lift_snd _ _ _, pullback.lift_fst _ _ _⟩
  have w₂ : a ≫ yF.x = (r ≫ I.m1.φ) ≫ Xo.univ.t.G.hom := by
    rw [Category.assoc, w₁, ← Category.assoc, hr₂, hx, Category.assoc]
  obtain ⟨zU, hz₁, hz₂⟩ : ∃ zU : (UnifPre.GF (R := T.V) (G := I.G.G) F).left ⟶ Gx yF.x,
      zU ≫ (snd (Over.mk yF.x) Xo.univ.t.G).left = r ≫ I.m1.φ ∧ zU ≫ (fst (Over.mk yF.x) Xo.univ.t.G).left = a :=
    ⟨pullback.lift (f := yF.x) (g := Xo.univ.t.G.hom) _ _ w₂, pullback.lift_snd _ _ _, pullback.lift_fst _ _ _⟩
  have hz₃ : zU ≫ (fst (Over.mk yF.x) Xo.univ.t.G).left ≫ spMap (algebraMap T.Fr F) = r ≫ I.t'.G.hom :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hz₂).trans hr₂.symm)
  have hc : zU ≫ pm = r ≫ g := by
    refine pullback.hom_ext (f := y.x) (g := Xo.univ.t.G.hom) ?_ ?_
    · exact (Category.assoc _ _ _).trans ((congrArg (zU ≫ ·) hp₂).trans (hz₃.trans
        ((congrArg (r ≫ ·) hg₂).symm.trans (Category.assoc _ _ _).symm)))
    · exact (Category.assoc _ _ _).trans ((congrArg (zU ≫ ·) hp₁).trans (hz₁.trans
        ((congrArg (r ≫ ·) hg₁).symm.trans (Category.assoc _ _ _).symm)))
  choose J₁ hJ₁ using fun χ : (UnifPre.GF (R := T.V) (G := I.G.G) F).left ⟶ Xo.univ.t.G.left =>
    exists_chart Xo.univ.t.PP.isLB (χ z)
  obtain ⟨j', hj'⟩ := exists_chart I.t'.PP.isLB (r z)
  have key := ht.2 _ r (𝟙 _) zU ((Category.id_comp _).trans hr₁.symm) hz₁ ((Category.id_comp _).trans hz₂.symm) hz₃
    z J₁ J₂ j' hJ₁ hJ₂ hj'
  have h₁ : r z ∈ (Xo.univ.t.PP.L.pull I.m1.φ).U (fun _ => J₁ (r ≫ I.m1.φ)) := mem_pull.2 (hJ₁ (r ≫ I.m1.φ))
  have le₁ : (Xo.univ.t.PP.L.pull I.m1.φ).U (fun _ => J₁ (r ≫ I.m1.φ)) ≤
      g ⁻¹ᵁ (PPx y.x).U (fun _ => J₁ (r ≫ I.m1.φ)) := fun x hx => Set.mem_iInter.2 fun _ => by
    have := mem_pull.1 hx
    rw [← hg₁] at this ⊢
    exact this
  have le₂ : (PPx yF.x).U (fun _ => J₁ (r ≫ I.m1.φ)) ≤ pm ⁻¹ᵁ (PPx y.x).U (fun _ => J₁ (r ≫ I.m1.φ)) :=
    fun x hx => Set.mem_iInter.2 fun _ => by
      have : (snd (Over.mk yF.x) Xo.univ.t.G).left x ∈ Xo.univ.t.PP.L.U (J₁ (r ≫ I.m1.φ)) := Set.mem_iInter.1 hx 0
      rw [← hp₁] at this
      exact this
  have h₂ : zU z ∈ (PPx yF.x).U (fun _ => J₁ (r ≫ I.m1.φ)) := Set.mem_iInter.2 fun _ => by
    have := hJ₁ (r ≫ I.m1.φ)
    generalize J₁ (r ≫ I.m1.φ) = i at this ⊢
    rw [← hz₁] at this
    exact this
  have v₁ : sval yF.s zU z J₁ = (gv I.w1 r z (fun _ => J₁ (r ≫ I.m1.φ)) j').val * gs r z _ (I.σ.f j') := by
    refine Eq.trans ?_ (gs_isoMaps I.maps1 r z _ j' h₁ hj')
    refine (sval_of yF.s zU z J₁ (fun _ => J₁ (r ≫ I.m1.φ)) (fun _ => congrArg J₁ hz₁)).trans ?_
    refine (congrArg (gs zU z _) (hpm _ le₂).symm).trans ((gs_appLE' zU pm z _ _ le₂ h₂ _).trans ?_)
    rw [hc]
    exact ((congrArg (gs r z _) (I.gen1 g hg₁ hg₂ _ le₁)).trans (gs_appLE' r g z _ _ le₁ h₁ _)).symm
  refine ((congrArg (fun q => sval ϑ q z J₂) ((Category.id_comp _).trans hr₁.symm)).trans
    (hϑ _ r z J₂ j' hJ₂ hj')).trans ?_
  rw [pow_one, pow_one] at key
  refine (Units.mul_left_inj (gv I.w1 r z (fun _ => J₁ (r ≫ I.m1.φ)) j')).1 (Eq.trans ?_ key.symm)
  refine Eq.trans ?_ (congrArg (· * _) v₁.symm)
  ring
end GlobalTheory.GeneratorFrame
end
end
section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.DVR.QForm Formalism.MainNotions.ModuliIntegralCharts.H1 Formalism.MainNotions.ModuliIntegralCharts.H1.ExpBijectiveUniformisation Formalism.MainNotions.ModuliIntegralCharts.H1.GSt
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.PowGerm GlobalTheory.PtTie
open ReciprocityTheory.ChartRestriction.G.TB (colM dAct)
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.thetaFrame_expansion_framedPoint_generator : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l), letI := H.starRing; ∀ (T : CDVR) (io : c.F →+* T.Fr) (y : letI := io.toAlgebra; FrPt Xo c T.Fr) (I : IntData Xo c T io y) (P : PELUnif (maximalIdeal T.V) I.G) (ϖ : T.V), Irreducible ϖ → ∀ (F : Type) [Field F] [Algebra T.Fr F], letI := io.toAlgebra; letI : Algebra c.F F := ((algebraMap T.Fr F).comp io).toAlgebra; ∀ (φ : T.Fr →ₐ[c.F] F), φ.toRingHom = algebraMap T.Fr F → ∀ (yF : FrPt Xo c F), FrMap φ y yF → ∀ (σ : P.U.toUnifPre.SecGF F 1) (θ : Fam P.D.toPre F 1), SecTieF I P F yF.x 1 σ yF.s → P.U.toUnifPre.ExpandsG F 1 σ θ → ThFrame P.D ϖ F θ := by
  first | exact @GlobalTheory.GeneratorFrame.main | exact GlobalTheory.GeneratorFrame.main | (intros; apply GlobalTheory.GeneratorFrame.main <;> assumption)
end
section
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.PtTie
open ReciprocityTheory.ChartRestriction.G.TB (dAct dLin)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.PlaceInt
open ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.DVR.QForm
namespace GlobalTheory.GeneratorNu
theorem main : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) (T : CDVR) (io : c.F →+* T.Fr) (y : IntFr Xo c T io) (I : IntData Xo c T io y.1) (P : PELUnif (maximalIdeal T.V) I.G), P.TorsionIso → ∀ (ϖ : T.V), Irreducible ϖ → ∀ (Q : P.D.toPre.X → ℤ), IsQ P.D.toPre ϖ Q → ∀ (F : Type) [Field F] [IsAlgClosed F] [Algebra T.Fr F] [Algebra T.V F] [IsScalarTower T.V T.Fr F] (v : AddValuation F (WithTop ℚ)), ValOver ϖ F v → ∀ (xF : Sp F ⟶ Xo.X) (h : ptO Xo xF ⟶ ptO Xo (xOf y)), h.left = spMap (algebraMap T.Fr F) → ∀ hh : SecN Xo xF 1, IsPullSec Xo.univ.t.G Xo.univ.t.PP.L ((1 : ℕ) : ℤ) (h ▷ Xo.univ.t.G) (whiskerRight_snd _ _) (sOf1 y) hh → (∀ σ s, SecTieF I P F xF 1 σ hh → P.U.toUnifPre.ExpandsG F 1 σ s → NuGe P.D Q F v 1 s 0) := by
  intro E _ _ _ H Dw l Xo c T io y I P _ ϖ hϖ Q hQ F _ _ _ _ _ v hv xF h hl hh hpull σ s htie hexp
  letI := io.toAlgebra
  letI : Algebra c.F F := ((algebraMap T.Fr F).comp io).toAlgebra
  let φ : T.Fr →ₐ[c.F] F := { algebraMap T.Fr F with commutes' := fun _ => rfl }
  obtain ⟨z, hz⟩ := GlobalTheory.Frames.FramedBaseChange.exists_frMap GlobalTheory.lawsFieldsSeparately.2.1 E H Dw l Xo c _ _ φ y.1
  have hx : xF = z.x := by
    have := Over.w h
    rw [hl] at this
    exact this.symm.trans hz.1.symm
  subst hx
  have hs : ∀ j, hh.f j = z.s.f j := by
    obtain ⟨-, -, pm, h1, h2, h3⟩ := hz
    have e : pm = (h ▷ Xo.univ.t.G).left := by
      apply pullback.hom_ext
      · refine h2.trans ?_
        have := congrArg Over.Hom.left (whiskerRight_fst h Xo.univ.t.G)
        rw [Over.comp_left, Over.comp_left, hl] at this
        exact this.symm
      · refine h1.trans ?_
        have := congrArg Over.Hom.left (whiskerRight_snd h Xo.univ.t.G)
        rw [Over.comp_left] at this
        exact this.symm
    subst e
    intro j
    exact (hpull j).trans (h3 j _)
  have hs' : hh = z.s := by
    cases hh
    rcases hzs : z.s with ⟨f, hf⟩
    rw [hzs] at hs
    congr
    exact funext hs
  subst hs'
  exact nuGe_of_thFrame hϖ P.D Q hQ F v hv s (GlobalTheory.T.thetaFrame_expansion_framedPoint_generator E H Dw l Xo c T io y.1 I P ϖ hϖ F φ rfl z hz σ s htie hexp)
end GlobalTheory.GeneratorNu
end
end
section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.PtTie
open ReciprocityTheory.ChartRestriction.G.TB (dAct dLin)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.PlaceInt
open ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.DVR.QForm
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.generator_section_expansion_nu_nonneg : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) (T : CDVR) (io : c.F →+* T.Fr) (y : IntFr Xo c T io) (I : IntData Xo c T io y.1) (P : PELUnif (maximalIdeal T.V) I.G), P.TorsionIso → ∀ (ϖ : T.V), Irreducible ϖ → ∀ (Q : P.D.toPre.X → ℤ), IsQ P.D.toPre ϖ Q → ∀ (F : Type) [Field F] [IsAlgClosed F] [Algebra T.Fr F] [Algebra T.V F] [IsScalarTower T.V T.Fr F] (v : AddValuation F (WithTop ℚ)), ValOver ϖ F v → ∀ (xF : Sp F ⟶ Xo.X) (h : ptO Xo xF ⟶ ptO Xo (xOf y)), h.left = spMap (algebraMap T.Fr F) → ∀ hh : SecN Xo xF 1, IsPullSec Xo.univ.t.G Xo.univ.t.PP.L ((1 : ℕ) : ℤ) (h ▷ Xo.univ.t.G) (whiskerRight_snd _ _) (sOf1 y) hh → (∀ σ s, SecTieF I P F xF 1 σ hh → P.U.toUnifPre.ExpandsG F 1 σ s → NuGe P.D Q F v 1 s 0) := by
  first | exact @GlobalTheory.GeneratorNu.main | exact GlobalTheory.GeneratorNu.main | (intros; apply GlobalTheory.GeneratorNu.main <;> assumption)
end
section
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.DVR.QForm Formalism.MainNotions.ModuliIntegralCharts.H1 Formalism.MainNotions.ModuliIntegralCharts.H1.ExpBijectiveUniformisation Formalism.MainNotions.ModuliIntegralCharts.H1.GSt
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.PowGerm GlobalTheory.PtTie
open ReciprocityTheory.ChartRestriction.G.TB (colM dAct)
namespace GlobalTheory.NormPullExp
section Norm
variable {S₁ S₂ S' Y : Scheme.{0}} {G₁ : Over S₁} {G₂ : Over S₂} {G' : Over S'} [GrpObj G₁] [IsCommMonObj G₁]
  [GrpObj G₂] [IsCommMonObj G₂] [GrpObj G'] [IsCommMonObj G']
theorem exists_norm (L₁ : RigLB G₁) (L₂ : RigLB G₂) (L' : RigLB G') {F₁ : G'.left ⟶ G₁.left} {F₂ : G'.left ⟶ G₂.left}
    {e₁ : (𝟙_ (Over S')).left ⟶ (𝟙_ (Over S₁)).left} {e₂ : (𝟙_ (Over S')).left ⟶ (𝟙_ (Over S₂)).left}
    {w₁ : LB.Iso L'.L (L₁.L.pull F₁)} {w₂ : LB.Iso L'.L (L₂.L.pull F₂)} (hw₁ : PGen w₁) (hw₂ : PGen w₂)
    (he₁ : eSec G' ≫ F₁ = e₁ ≫ eSec G₁) (he₂ : eSec G' ≫ F₂ = e₂ ≫ eSec G₂)
    (r₁ : PMaps w₁ (K := PUnit) (fun _ => eSec G') (fun _ => eSec G₁) (fun _ => 1) L'.rig L₁.rig e₁)
    (r₂ : PMaps w₂ (K := PUnit) (fun _ => eSec G') (fun _ => eSec G₂) (fun _ => 1) L'.rig L₂.rig e₂)
    (a' : G'.left ⟶ G'.left) (a₁ : G₁.left ⟶ G₁.left) (ha₁ : a' ≫ F₁ = F₁ ≫ a₁) (h0 : eSec G' ≫ a' = eSec G')
    (ψ : Y ⟶ G'.left) (g₀ g₁ : Y ⟶ G₂.left) (hg₀ : ψ ≫ F₂ = g₀) (hg₁ : (ψ ≫ a') ≫ F₂ = g₁)
    (o : (𝟙_ (Over S')).left ⟶ Y) (ho : o ≫ ψ = eSec G') (a b : ℤ)
    (α₀ : LB.Gen (LB.LinComb L₁.L (K := Fin 2) ![𝟙 G₁.left, a₁] ![a, -b])) (hα : α₀.IsGen)
    (hc : LB.Gen.Corr L₁.L _ _ _ _ (LB.pullGen L₁.L _ _ α₀ (eSec G₁))
      (LB.mulGen L₁.L _ _ _ _ (rigPow G₁ L₁.L L₁.rig a) (rigPow G₁ L₁.L L₁.rig (-b)))) :
    ∃ u : LB.Gen (LB.LinComb L₂.L (K := Fin 2) ![g₀, g₁] ![a, -b]), u.IsGen ∧
      (∀ (Z : Scheme.{0}) (r : Z ⟶ (𝟙_ (Over S')).left) (z : Z) (J₂), Good L₂.L z J₂ →
        val u (r ≫ o) z J₂ = val L₂.rig (r ≫ e₂) z J₂ ^ (a - b)) ∧
      ∀ (Z : Scheme.{0}) (r : Z ⟶ Y) (z : Z) (J₁ J₂ J'), Good L₁.L z J₁ → Good L₂.L z J₂ → Good L'.L z J' →
        val u r z J₂ = val α₀ ((r ≫ ψ) ≫ F₁) z J₁ *
          (ratio w₁ w₂ (r ≫ ψ) z J₁ J₂ J' ^ a * ratio w₁ w₂ ((r ≫ ψ) ≫ a') z J₁ J₂ J' ^ (-b)) := by
  have e₁' : ∀ k, (![ψ, ψ ≫ a'] : Fin 2 → _) k ≫ F₁ = (ψ ≫ F₁) ≫ (![𝟙 G₁.left, a₁] : Fin 2 → _) k := fun k => by
    fin_cases k
    · exact (Category.comp_id _).symm
    · show (ψ ≫ a') ≫ F₁ = (ψ ≫ F₁) ≫ a₁
      rw [Category.assoc, Category.assoc, ha₁]
  have e₂' : ∀ k, (![ψ, ψ ≫ a'] : Fin 2 → _) k ≫ F₂ = (![g₀, g₁] : Fin 2 → _) k := fun k => by
    fin_cases k
    · exact hg₀
    · exact hg₁
  obtain ⟨u, hu, hv⟩ := exists_transport L₁.isLB L₂.isLB L'.isLB hw₁ hw₂ (K := Fin 2) ![ψ, ψ ≫ a'] e₁' e₂' ![a, -b]
    (LB.pullGen L₁.L _ _ α₀ (ψ ≫ F₁)) (pullGen_isGen _ _ _ _ hα _)
  have main : ∀ (Z : Scheme.{0}) (r : Z ⟶ Y) (z : Z) (J₁ J₂ J'), Good L₁.L z J₁ → Good L₂.L z J₂ → Good L'.L z J' →
        val u r z J₂ = val α₀ ((r ≫ ψ) ≫ F₁) z J₁ *
          (ratio w₁ w₂ (r ≫ ψ) z J₁ J₂ J' ^ a * ratio w₁ w₂ ((r ≫ ψ) ≫ a') z J₁ J₂ J' ^ (-b)) := by
    intro Z r z J₁ J₂ J' hJ₁ hJ₂ hJ'
    have f₁ := fun k => (congrArg (r ≫ ·) (e₁' k).symm).trans (Category.assoc _ _ _).symm
    have f₂ := fun k => (congrArg (r ≫ ·) (e₂' k).symm).trans (Category.assoc _ _ _).symm
    have := hv Z r z (fun k => J₁ ((r ≫ (![ψ, ψ ≫ a'] : Fin 2 → _) k) ≫ F₁))
      (fun k => J₂ ((r ≫ (![ψ, ψ ≫ a'] : Fin 2 → _) k) ≫ F₂)) (fun k => J' (r ≫ (![ψ, ψ ≫ a'] : Fin 2 → _) k))
      (Set.mem_iInter.2 fun k => (congrArg (fun q => q z ∈ L₁.L.U (J₁ ((r ≫ (![ψ, ψ ≫ a'] : Fin 2 → _) k) ≫ F₁))) (f₁ k)).mpr (hJ₁ _))
      (Set.mem_iInter.2 fun k => (congrArg (fun q => q z ∈ L₂.L.U (J₂ ((r ≫ (![ψ, ψ ≫ a'] : Fin 2 → _) k) ≫ F₂))) (f₂ k)).mpr (hJ₂ _)) (hJ'.mem _ r)
    rw [← val_of u r z J₂ _ (fun k => congrArg J₂ (f₂ k)), ← val_of _ r z J₁ _ (fun k => congrArg J₁ (f₁ k)),
      val_pull hJ₁, Fin.prod_univ_two] at this
    rw [Category.assoc r ψ F₁, Category.assoc r ψ a']
    exact this
  refine ⟨u, hu, fun Z r z J₂ hJ₂ => ?_, main⟩
  choose J₁ hJ₁ using fun χ : Z ⟶ G₁.left => exists_chart L₁.isLB (χ z)
  choose J' hJ' using fun χ : Z ⟶ G'.left => exists_chart L'.isLB (χ z)
  have c := val_corr hJ₁ hc (r ≫ e₁)
  rw [val_pull hJ₁, val_mul hJ₁] at c
  have p : ∀ k : ℤ, val (rigPow G₁ L₁.L L₁.rig k) (r ≫ e₁) z J₁ = val L₁.rig (r ≫ e₁) z J₁ ^ k := fun k =>
    map_zpow _ _ _
  rw [main Z _ z J₁ J₂ J' hJ₁ hJ₂ hJ', Category.assoc r o ψ, ho, Category.assoc r _ a', h0, Category.assoc r _ F₁,
    he₁, ← Category.assoc, c, p, p, rig_val he₁ r₁ r z hJ₁ hJ', rig_val he₂ r₂ r z hJ₂ hJ', ratio, sub_eq_add_neg,
    zpow_add, _root_.mul_mul_mul_comm, ← mul_zpow, ← mul_zpow, mul_right_comm, mul_div_cancel]
end Norm
end GlobalTheory.NormPullExp
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
attribute [local instance] Over.cartesianMonoidalCategory
open scoped CategoryTheory.Obj
namespace GlobalTheory.MixedCross
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
theorem main : lemmaBSt.{0} → ∀ (V : Type) [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] (E : Type) [Field E] [NumberField E] [NumberField.IsCMField E] (H : Geo.Tor.Host E) (t : Geo.Tor.SAB H (Spec (CommRingCat.of V))) (P : Geo.Tor.PELUnif (maximalIdeal V) t) (a : NumberField.RingOfIntegers E) (N : ℕ), (letI := H.starRing; a * star a = (N : NumberField.RingOfIntegers E)) → 0 < N → letI := H.starRing;  ∀ (X : LB.Gen (LB.LinComb P.D.toPre.P.L (K := Fin 2) ![𝟙 P.D.toPre.P.A.left, (P.oD.onB.act a).left] ![((1 * N : ℕ) : ℤ), -((1 : ℕ) : ℤ)])) (k₁ k₂ m₁ m₂ : ℕ), m₁ * k₁ = m₂ * k₂ → ∀ (σ₁ : H0 P.U.LG.L (k₁ * N)) (τ₁ : H0 P.U.LG.L k₁) (σ₂ : H0 P.U.LG.L (k₂ * N)) (τ₂ : H0 P.U.LG.L k₂), (∀ e : ℕ, (∀ (Z : Scheme.{0}) (r : Z ⟶ (thickObj V (maximalIdeal V) e t.G).left) (z : Z) (J), Geo.Tor.Good P.D.toPre.P.L z J → ∀ jL jL', (r ≫ fGl (maximalIdeal V) t.G e) z ∈ P.U.LG.L.U jL → ((r ≫ ((Over.pullback (thick V (maximalIdeal V) e)).map (t.act.act a)).left) ≫ fGl (maximalIdeal V) t.G e) z ∈ P.U.LG.L.U jL' → (wv P.U.toUnifPre e r z (J (r ≫ pGl P.U.toUnifPre e)) jL ^ (k₁ * N)).val * sv P.U.toUnifPre (k₁ * N) σ₁ (r ≫ fGl (maximalIdeal V) t.G e) z jL = (Geo.Tor.val X (r ≫ pGl P.U.toUnifPre e) z J ^ k₁).val * ((wv P.U.toUnifPre e (r ≫ ((Over.pullback (thick V (maximalIdeal V) e)).map (t.act.act a)).left) z (J ((r ≫ ((Over.pullback (thick V (maximalIdeal V) e)).map (t.act.act a)).left) ≫ pGl P.U.toUnifPre e)) jL' ^ k₁).val * sv P.U.toUnifPre k₁ τ₁ ((r ≫ ((Over.pullback (thick V (maximalIdeal V) e)).map (t.act.act a)).left) ≫ fGl (maximalIdeal V) t.G e) z jL'))) → (∀ e : ℕ, (∀ (Z : Scheme.{0}) (r : Z ⟶ (thickObj V (maximalIdeal V) e t.G).left) (z : Z) (J), Geo.Tor.Good P.D.toPre.P.L z J → ∀ jL jL', (r ≫ fGl (maximalIdeal V) t.G e) z ∈ P.U.LG.L.U jL → ((r ≫ ((Over.pullback (thick V (maximalIdeal V) e)).map (t.act.act a)).left) ≫ fGl (maximalIdeal V) t.G e) z ∈ P.U.LG.L.U jL' → (wv P.U.toUnifPre e r z (J (r ≫ pGl P.U.toUnifPre e)) jL ^ (k₂ * N)).val * sv P.U.toUnifPre (k₂ * N) σ₂ (r ≫ fGl (maximalIdeal V) t.G e) z jL = (Geo.Tor.val X (r ≫ pGl P.U.toUnifPre e) z J ^ k₂).val * ((wv P.U.toUnifPre e (r ≫ ((Over.pullback (thick V (maximalIdeal V) e)).map (t.act.act a)).left) z (J ((r ≫ ((Over.pullback (thick V (maximalIdeal V) e)).map (t.act.act a)).left) ≫ pGl P.U.toUnifPre e)) jL' ^ k₂).val * sv P.U.toUnifPre k₂ τ₂ ((r ≫ ((Over.pullback (thick V (maximalIdeal V) e)).map (t.act.act a)).left) ≫ fGl (maximalIdeal V) t.G e) z jL'))) → ∀ (Z : Scheme.{0}) (r : Z ⟶ t.G.left) (y : Z) (J), Geo.Tor.Good P.U.LG.L y J → Geo.Tor.sval σ₁ r y J ^ m₁ * Geo.Tor.sval τ₂ (r ≫ (t.act.act a).left) y J ^ m₂ = Geo.Tor.sval σ₂ r y J ^ m₂ * Geo.Tor.sval τ₁ (r ≫ (t.act.act a).left) y J ^ m₁ := by
  intro hB V _ _ _ E _ _ _ H t P a N haN hN X k₁ k₂ m₁ m₂ hm σ₁ τ₁ σ₂ τ₂ h₁ h₂
  classical
  have : Smooth t.G.hom := t.semi.smooth
  have : IsSeparated t.G.hom := t.semi.separated
  have : QuasiCompact t.G.hom := t.semi.quasiCompact
  have : GeometricallyConnected t.G.hom := t.semi.geomConnected
  have hL : P.U.LG.L.IsLB := P.U.LG.isLB
  have hD : P.D.toPre.P.L.IsLB := P.D.toPre.P.isLB
  have eA : ∀ (Z : Scheme.{0}) (r : Z ⟶ t.G.left) (y : Z) (J : (Z ⟶ t.G.left) → P.U.LG.L.ι), Good P.U.LG.L y J →
      sval (H1.SectionArithmetic.mulSec (H1.SectionArithmetic.powSec (fun _ : Fin m₁ => σ₁)) (H1.SectionArithmetic.pullSec (H1.SectionArithmetic.powSec (fun _ : Fin m₂ => τ₂)) (t.act.act a).left)) r y J = sval σ₁ r y J ^ m₁ * sval τ₂ (r ≫ (t.act.act a).left) y J ^ m₂ := by
    intro Z r y J hJ
    rw [H1.SectionArithmetic.sval_mulSec _ _ r y hJ, H1.SectionArithmetic.sval_pullSec _ _ r y hJ, H1.SectionArithmetic.sval_powSec _ r y hJ,
      H1.SectionArithmetic.sval_powSec _ _ y hJ]
    simp [Finset.prod_const]
  have eB : ∀ (Z : Scheme.{0}) (r : Z ⟶ t.G.left) (y : Z) (J : (Z ⟶ t.G.left) → P.U.LG.L.ι), Good P.U.LG.L y J →
      sval (H1.SectionArithmetic.mulSec (H1.SectionArithmetic.powSec (fun _ : Fin m₂ => σ₂)) (H1.SectionArithmetic.pullSec (H1.SectionArithmetic.powSec (fun _ : Fin m₁ => τ₁)) (t.act.act a).left)) r y J = sval σ₂ r y J ^ m₂ * sval τ₁ (r ≫ (t.act.act a).left) y J ^ m₁ := by
    intro Z r y J hJ
    rw [H1.SectionArithmetic.sval_mulSec _ _ r y hJ, H1.SectionArithmetic.sval_pullSec _ _ r y hJ, H1.SectionArithmetic.sval_powSec _ r y hJ,
      H1.SectionArithmetic.sval_powSec _ _ y hJ]
    simp [Finset.prod_const]
  obtain ⟨B', hB'⟩ : ∃ B' : type_of% (H1.SectionArithmetic.mulSec (H1.SectionArithmetic.powSec (fun _ : Fin m₁ => σ₁)) (H1.SectionArithmetic.pullSec (H1.SectionArithmetic.powSec (fun _ : Fin m₂ => τ₂)) (t.act.act a).left)),
      ∀ (Z : Scheme.{0}) (r : Z ⟶ t.G.left) (z : Z) (J : (Z ⟶ t.G.left) → P.U.LG.L.ι), Good P.U.LG.L z J →
        sval B' r z J = sval (H1.SectionArithmetic.mulSec (H1.SectionArithmetic.powSec (fun _ : Fin m₂ => σ₂)) (H1.SectionArithmetic.pullSec (H1.SectionArithmetic.powSec (fun _ : Fin m₁ => τ₁)) (t.act.act a).left)) r z J := by
    refine exists_sec hL ?_ _
    intro U _ h
    simp only [Fintype.prod_sum_type, Finset.prod_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      Sum.elim_inl, Sum.elim_inr, Category.comp_id]
    have hz : (m₁ : ℤ) * k₁ = m₂ * k₂ := by exact_mod_cast hm
    simp only [← zpow_natCast, ← zpow_mul]
    congr 2
    · push_cast
      linear_combination (-(N : ℤ)) * hz
    · push_cast
      linear_combination hz
  have hthick : ∀ (e : ℕ) (z : (thickObj V (maximalIdeal V) e t.G).left)
      (J : ((thickObj V (maximalIdeal V) e t.G).left ⟶ t.G.left) → P.U.LG.L.ι), Good P.U.LG.L z J →
      sval (H1.SectionArithmetic.mulSec (H1.SectionArithmetic.powSec (fun _ : Fin m₁ => σ₁)) (H1.SectionArithmetic.pullSec (H1.SectionArithmetic.powSec (fun _ : Fin m₂ => τ₂)) (t.act.act a).left)) (fGl (maximalIdeal V) t.G e) z J = sval B' (fGl (maximalIdeal V) t.G e) z J := by
    intro e z J hJ
    rw [hB' _ _ z J hJ, eA _ _ z J hJ, eB _ _ z J hJ]
    obtain ⟨JD, hJD, -⟩ := exists_good P.D.toPre.P.L hD z (K := Empty) Empty.elim Empty.elim
      (fun a => a.elim) (fun a => a.elim)
    have m1 : (𝟙 _ ≫ fGl (maximalIdeal V) t.G e) z ∈ P.U.LG.L.U (J (fGl (maximalIdeal V) t.G e ≫ 𝟙 t.G.left)) := by
      simpa using hJ (fGl (maximalIdeal V) t.G e ≫ 𝟙 t.G.left)
    have m2 : ((𝟙 _ ≫ ((Over.pullback (thick V (maximalIdeal V) e)).map (t.act.act a)).left) ≫
        fGl (maximalIdeal V) t.G e) z ∈
          P.U.LG.L.U (J ((fGl (maximalIdeal V) t.G e ≫ (t.act.act a).left) ≫ 𝟙 t.G.left)) := by
      have hz := hJ ((fGl (maximalIdeal V) t.G e ≫ (t.act.act a).left) ≫ 𝟙 t.G.left)
      have eq : (𝟙 _ ≫ ((Over.pullback (thick V (maximalIdeal V) e)).map (t.act.act a)).left) ≫
          fGl (maximalIdeal V) t.G e = (fGl (maximalIdeal V) t.G e ≫ (t.act.act a).left) ≫ 𝟙 t.G.left := by
        rw [Category.id_comp, Category.comp_id]
        exact fstG_act _ _ _
      rw [eq]
      exact hz
    have c := cross_pow _ _ _ hm _ _ _ _ (h₁ e _ (𝟙 _) z JD hJD _ _ m1 m2) (h₂ e _ (𝟙 _) z JD hJD _ _ m1 m2)
    unfold sv at c
    simp only [Category.id_comp, fGl, fstG_act] at c
    unfold sval
    simp only [fGl]
    exact c
  intro Z r y J hJ
  rw [← eA Z r y J hJ, ← eB Z r y J hJ, ← hB' Z r y J hJ]
  have hAB := sec_eq_of_thick hB t.G hL _ B' hthick
  unfold sval
  rw [hAB]
end GlobalTheory.MixedCross
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
attribute [local instance] Over.cartesianMonoidalCategory
open scoped CategoryTheory.Obj
namespace GlobalTheory.GenericCross
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
theorem main : Laws → ∀ (V : Type) [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] (E : Type) [Field E] [NumberField E] [NumberField.IsCMField E] (H : Geo.Tor.Host E) (t : Geo.Tor.SAB H (Spec (CommRingCat.of V))) (P : Geo.Tor.PELUnif (maximalIdeal V) t) (a : NumberField.RingOfIntegers E) (N : ℕ), (letI := H.starRing; a * star a = (N : NumberField.RingOfIntegers E)) → 0 < N → letI := H.starRing;  ∀ (k₁ : ℕ) (s₁ : P.U.SecK k₁) (F₁ : Fam P.D.toPre (FractionRing V) k₁) (u₁ : P.U.SecK (k₁ * N)) (F₁' : Fam P.D.toPre (FractionRing V) (k₁ * N)), P.U.Expands k₁ s₁ F₁ → P.U.Expands (k₁ * N) u₁ F₁' → PullAl P.D (FractionRing V) P.oD a k₁ N F₁ F₁' → ∀ (k₂ : ℕ) (s₂ : P.U.SecK k₂) (F₂ : Fam P.D.toPre (FractionRing V) k₂) (u₂ : P.U.SecK (k₂ * N)) (F₂' : Fam P.D.toPre (FractionRing V) (k₂ * N)), P.U.Expands k₂ s₂ F₂ → P.U.Expands (k₂ * N) u₂ F₂' → PullAl P.D (FractionRing V) P.oD a k₂ N F₂ F₂' → ∀ m₁ m₂ : ℕ, m₁ * k₁ = m₂ * k₂ → ∀ (y : (pullback t.G.hom (jK V) : Scheme.{0})) (J), Geo.Tor.Good P.U.LG.L y J → Geo.Tor.sval u₁ (𝟙 _) y J ^ m₁ * Geo.Tor.sval s₂ (endK (t.act.act a)) y J ^ m₂ = Geo.Tor.sval u₂ (𝟙 _) y J ^ m₂ * Geo.Tor.sval s₁ (endK (t.act.act a)) y J ^ m₁ := by
  intro hL V _ _ _ E _ _ _ H t P a N hN hN0 k₁ s₁ F₁ u₁ F₁' he₁ he₁' hp₁ k₂ s₂ F₂ u₂ F₂' he₂ he₂' hp₂
    m₁ m₂ hm y J hJ
  let _ : StarRing (NumberField.RingOfIntegers E) := H.starRing
  obtain ⟨uΨ, huΨ, -⟩ := P.w0
  obtain ⟨X, hX, hXc⟩ := exists_XB (D := P.D) (hL := P.D.toPre.P.isLB) (oa := P.oD) (w0 := H.w0) (uΨ := uΨ)
    (huΨ := huΨ) (a := a) (N := N) (hN := hN) (hN1 := by omega) (k := 1)
  obtain ⟨c₁, σ₁, τ₁, hc₁, hτ₁, hσ₁, ht₁⟩ := GlobalTheory.PullExpInt.main hL.globalFns V E H t P a N hN hN0 X hX hXc
    k₁ s₁ F₁ u₁ F₁' he₁ he₁' hp₁
  obtain ⟨c₂, σ₂, τ₂, hc₂, hτ₂, hσ₂, ht₂⟩ := GlobalTheory.PullExpInt.main hL.globalFns V E H t P a N hN hN0 X hX hXc
    k₂ s₂ F₂ u₂ F₂' he₂ he₂' hp₂
  have hx := GlobalTheory.MixedCross.main hL.lemmaB V E H t P a N hN hN0 X k₁ k₂ m₁ m₂ hm σ₁ τ₁ σ₂ τ₂ ht₁ ht₂ _
    (pullback.fst t.G.hom (jK V)) y J hJ
  have e₁ := GlobalTheory.PullIntegral.sval_of_secScal hσ₁ (𝟙 _) y hJ
  have e₂ := GlobalTheory.PullIntegral.sval_of_secScal hσ₂ (𝟙 _) y hJ
  have f₁ := GlobalTheory.PullIntegral.sval_of_secScal hτ₁ (endK (t.act.act a)) y hJ
  have f₂ := GlobalTheory.PullIntegral.sval_of_secScal hτ₂ (endK (t.act.act a)) y hJ
  rw [gs_scal, Category.id_comp, Category.id_comp] at e₁ e₂
  rw [gs_scal, endK_fst, ← Category.assoc, endK_snd] at f₁ f₂
  rw [e₁, e₂, f₁, f₂] at hx
  have hu : IsUnit (cst (pullback.snd t.G.hom (jK V) ≫ jK V) y c₁ ^ m₁ *
      cst (pullback.snd t.G.hom (jK V) ≫ jK V) y c₂ ^ m₂) :=
    ((isUnit_cst _ y hc₁).pow m₁).mul ((isUnit_cst _ y hc₂).pow m₂)
  apply hu.mul_left_cancel
  linear_combination hx
end GlobalTheory.GenericCross
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
attribute [local instance] Over.cartesianMonoidalCategory
open scoped CategoryTheory.Obj
theorem _root_.GlobalTheory.T.mixed_cross_identity_genericFibre : Laws → ∀ (V : Type) [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] (E : Type) [Field E] [NumberField E] [NumberField.IsCMField E] (H : Geo.Tor.Host E) (t : Geo.Tor.SAB H (Spec (CommRingCat.of V))) (P : Geo.Tor.PELUnif (maximalIdeal V) t) (a : NumberField.RingOfIntegers E) (N : ℕ), (letI := H.starRing; a * star a = (N : NumberField.RingOfIntegers E)) → 0 < N → letI := H.starRing;  ∀ (k₁ : ℕ) (s₁ : P.U.SecK k₁) (F₁ : Fam P.D.toPre (FractionRing V) k₁) (u₁ : P.U.SecK (k₁ * N)) (F₁' : Fam P.D.toPre (FractionRing V) (k₁ * N)), P.U.Expands k₁ s₁ F₁ → P.U.Expands (k₁ * N) u₁ F₁' → PullAl P.D (FractionRing V) P.oD a k₁ N F₁ F₁' → ∀ (k₂ : ℕ) (s₂ : P.U.SecK k₂) (F₂ : Fam P.D.toPre (FractionRing V) k₂) (u₂ : P.U.SecK (k₂ * N)) (F₂' : Fam P.D.toPre (FractionRing V) (k₂ * N)), P.U.Expands k₂ s₂ F₂ → P.U.Expands (k₂ * N) u₂ F₂' → PullAl P.D (FractionRing V) P.oD a k₂ N F₂ F₂' → ∀ m₁ m₂ : ℕ, m₁ * k₁ = m₂ * k₂ → ∀ (y : (pullback t.G.hom (jK V) : Scheme.{0})) (J), Geo.Tor.Good P.U.LG.L y J → Geo.Tor.sval u₁ (𝟙 _) y J ^ m₁ * Geo.Tor.sval s₂ (endK (t.act.act a)) y J ^ m₂ = Geo.Tor.sval u₂ (𝟙 _) y J ^ m₂ * Geo.Tor.sval s₁ (endK (t.act.act a)) y J ^ m₁ := by
  first | exact @GlobalTheory.GenericCross.main | exact GlobalTheory.GenericCross.main | (intros; apply GlobalTheory.GenericCross.main <;> assumption)
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
attribute [local instance] Over.cartesianMonoidalCategory
open scoped CategoryTheory.Obj
namespace GlobalTheory.PullExpansion
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
theorem expands_pull_of_four_le : Laws → ∀ (V : Type) [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] (E : Type) [Field E] [NumberField E] [NumberField.IsCMField E] (H : Geo.Tor.Host E) (t : Geo.Tor.SAB H (Spec (CommRingCat.of V))) (P : Geo.Tor.PELUnif (maximalIdeal V) t) (a : NumberField.RingOfIntegers E) (N : ℕ), (letI := H.starRing; a * star a = (N : NumberField.RingOfIntegers E)) → 0 < N → letI := H.starRing;  ∀ k : ℕ, 4 ≤ k → ∀ (s : P.U.SecK k) (F : Fam P.D.toPre (FractionRing V) k), P.U.Expands k s F → ∀ s' : P.U.SecK (k * N), IsPullByEnd P.U (t.act.act a) k N s s' → ∃ F' : Fam P.D.toPre (FractionRing V) (k * N), P.U.Expands (k * N) s' F' ∧ PullAl P.D (FractionRing V) P.oD a k N F F' := by
  intro hLaws V _ _ _ E _ _ _ H t P a N hN hN0
  letI := H.starRing
  intro k hk s F hs s' hs'
  obtain ⟨uΨ, huΨ, -, -⟩ := P.w0
  have hM : P.D.toPre.P.L.IsLB := P.D.toPre.P.isLB
  have hL : P.U.LG.L.IsLB := P.U.LG.isLB
  have hk1 : 1 ≤ k := by omega
  have hkN : 1 ≤ k * N := Nat.mul_pos hk1 hN0
  choose Fx hFx hFu using (P.U.expand k hk1).1
  choose Fp hFp using fun F : Fam P.D.toPre (FractionRing V) k =>
    exists_pullAl P.D (FractionRing V) hM P.oD H.w0 uΨ huΨ a N hN hN0 k F
      (pullSecs_fe' P.D (FractionRing V) hLaws.globalFns hM P.oD H.w0 P.w0 uΨ huΨ a N hN hN0 k F)
  choose sp hsp _ using (P.U.expand (k * N) hkN).2
  obtain rfl : F = Fx s := hFu s F hs
  refine ⟨Fp (Fx s), ?_, hFp _⟩
  obtain ⟨u, hu, hn, hrel⟩ := hs'
  haveI : IsMonHom (t.act.act a) := t.act.hom a
  have hF : FormEq (fun _ : Fin 1 => gK (G := t.G)) (fun _ => ((k * N : ℕ) : ℤ))
      (Sum.elim (fun _ : Fin 1 => endK (t.act.act a) ≫ gK) ![gK, endK (t.act.act a) ≫ gK])
      (Sum.elim (fun _ : Fin 1 => (k : ℤ)) ![((k * N : ℕ) : ℤ), -(k : ℤ)]) := fun U _ g => by
    simp only [Fintype.prod_sum_type, Fin.prod_univ_two, Fin.prod_univ_one, Sum.elim_inl, Sum.elim_inr,
      Matrix.cons_val_zero, Matrix.cons_val_one, zpow_neg]
    rw [mul_left_comm, mul_inv_cancel, _root_.mul_one]
  obtain ⟨c, hc⟩ := GlobalTheory.SectionRatio.ratio_glue _ _ P.U.LG.L hL _ _ _ _ _ (fun _ : Fin 1 => gK) _ _ _
    (endK (t.act.act a)) hF u hu (P.U.SecK k) (fun s₀ => sp (Fp (Fx s₀))) (fun s₀ => s₀)
    (fun y J hJ => GlobalTheory.GenericGenerated.exists_secK_isUnit hLaws.ample V _ P.D P.A t.G P.U.toUnifPre k hk _ _ y J hJ)
    (fun i i' y J hJ => by
      have e := GlobalTheory.T.mixed_cross_identity_genericFibre hLaws V E H t P a N hN hN0 k i _ _ _ (hFx i) (hsp _) (hFp _) k i' _ _ _ (hFx i') (hsp _)
        (hFp _) 1 1 rfl y J hJ
      simpa only [pow_one] using e)
  obtain ⟨c₀, rfl⟩ := (GlobalTheory.unifPre_genericFibre_surjective_appTop_and_isIntegral hLaws.globalFns V _ P.D P.A t.G
    P.U.toUnifPre).1 c
  have hF' := fun (U : Type) (i : CommGroup U) g => (@hF U i g).symm
  have hc₀ : c₀ = 1 := fn_ext (V := ⊤) fun y _ => by
    choose J hJ using fun χ : Spec (CommRingCat.of (FractionRing V)) ⟶ t.G.left => exists_chart hL (χ y)
    have hJ' : Good P.U.LG.L y J := hJ
    obtain ⟨s₀, hs₀⟩ := GlobalTheory.GenericGenerated.exists_secK_isUnit hLaws.ample V _ P.D P.A t.G P.U.toUnifPre k hk _
      unitK y J hJ'
    obtain ⟨b, hb⟩ := exists_sec hL hF' (pullMulSec s₀ (endK (t.act.act a)) u hu)
    have e₁ := sval_eq_mul_of_id hL (sp (Fp (Fx s₀))) b _ (fun y J hJ => by
      rw [hb _ _ y J hJ, sval_pullMulSec _ _ u hu _ y hJ, Category.id_comp]
      exact hc s₀ y J hJ) unitK y J hJ'
    rw [hb _ _ y J hJ', sval_pullMulSec _ _ u hu _ y hJ', unitK_endK] at e₁
    have e₂ := GlobalTheory.T.value_at_unitSection_genericFibre hLaws V E H t P a N hN hN0 k s₀ _ _ _ (hFx s₀) (hsp _) (hFp _) y J hJ'
    have e₃ : val u unitK y J = val (L := P.U.LG.L) P.U.LG.rig (jK V) y J ^ (k * (N - 1)) := by
      have e := val_corr hJ' hn (𝟙 _)
      rw [val_pull hJ', val_pull hJ', Category.id_comp, Category.id_comp, val_pow] at e
      exact e
    have e₄ : gs unitK y ⊤ ((pullback.snd t.G.hom (jK V)).appTop.hom c₀) = gs (𝟙 _) y ⊤ c₀ :=
      (gs_pull unitK (pullback.snd t.G.hom (jK V)) y ⊤ trivial c₀).trans (by rw [unitK_snd])
    rw [e₂, e₃, e₄] at e₁
    rw [gs_eq (𝟙 _) y ⊤ trivial 1, map_one, map_one]
    refine (hs₀.mul (Units.isUnit (val (L := P.U.LG.L) P.U.LG.rig (jK V) y J ^ (k * (N - 1))))).mul_right_cancel ?_
    rw [← e₁, _root_.one_mul, mul_comm]
  have hss : s' = sp (Fp (Fx s)) := SecOps.sec_ext (sec_ext_val hL fun y J hJ => by
    rw [(secRel_iff hL _ _ _ _ _ _ _ _ _ u).1 hrel _ (𝟙 _) y J hJ, Category.id_comp, hc s y J hJ, hc₀, map_one,
      gs_eq (𝟙 _) y ⊤ trivial 1, map_one, map_one, _root_.one_mul])
  rw [hss]
  exact hsp _
end GlobalTheory.PullExpansion
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
attribute [local instance] Over.cartesianMonoidalCategory
open scoped CategoryTheory.Obj
theorem _root_.GlobalTheory.T.expansion_commutes_pullback_cmEndo_four_le : Laws → ∀ (V : Type) [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] (E : Type) [Field E] [NumberField E] [NumberField.IsCMField E] (H : Geo.Tor.Host E) (t : Geo.Tor.SAB H (Spec (CommRingCat.of V))) (P : Geo.Tor.PELUnif (maximalIdeal V) t) (a : NumberField.RingOfIntegers E) (N : ℕ), (letI := H.starRing; a * star a = (N : NumberField.RingOfIntegers E)) → 0 < N → letI := H.starRing;  ∀ k : ℕ, 4 ≤ k → ∀ (s : P.U.SecK k) (F : Fam P.D.toPre (FractionRing V) k), P.U.Expands k s F → ∀ s' : P.U.SecK (k * N), IsPullByEnd P.U (t.act.act a) k N s s' → ∃ F' : Fam P.D.toPre (FractionRing V) (k * N), P.U.Expands (k * N) s' F' ∧ PullAl P.D (FractionRing V) P.oD a k N F F' := by
  first | exact @GlobalTheory.PullExpansion.expands_pull_of_four_le | exact GlobalTheory.PullExpansion.expands_pull_of_four_le | (intros; apply GlobalTheory.PullExpansion.expands_pull_of_four_le <;> assumption)
end
section
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
attribute [local instance] Over.cartesianMonoidalCategory
open scoped CategoryTheory.Obj
namespace GlobalTheory.PullLevelOne
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
theorem expands_pull_level_one : Laws → ∀ (V : Type) [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] (E : Type) [Field E] [NumberField E] [NumberField.IsCMField E] (H : Geo.Tor.Host E) (t : Geo.Tor.SAB H (Spec (CommRingCat.of V))) (P : Geo.Tor.PELUnif (maximalIdeal V) t) (a : NumberField.RingOfIntegers E) (N : ℕ), (letI := H.starRing; a * star a = (N : NumberField.RingOfIntegers E)) → 0 < N → letI := H.starRing;  ∀ (s : P.U.SecK 1) (F : Fam P.D.toPre (FractionRing V) 1), P.U.Expands 1 s F → ∀ s' : P.U.SecK (1 * N), IsPullByEnd P.U (t.act.act a) 1 N s s' → ∃ F' : Fam P.D.toPre (FractionRing V) (1 * N), P.U.Expands (1 * N) s' F' ∧ PullAl P.D (FractionRing V) P.oD a 1 N F F' := by
  intro hLaws V _ _ _ E _ _ _ H t P a N hN hN0
  let := H.starRing
  intro s F hs s' hs'
  obtain ⟨uΨ, huΨ, -, -⟩ := P.w0
  have hM : P.D.toPre.P.L.IsLB := P.D.toPre.P.isLB
  obtain ⟨F', hF'⟩ := exists_pullAl P.D (FractionRing V) hM P.oD H.w0 uΨ huΨ a N hN hN0 1 F
    (pullSecs_fe' P.D (FractionRing V) hLaws.globalFns hM P.oD H.w0 P.w0 uΨ huΨ a N hN hN0 1 F)
  obtain ⟨s'', hs'', -⟩ := (P.U.expand (1 * N) (by omega)).2 F'
  obtain ⟨c, hc, hpow⟩ := exists_pull_pow P.U _ N s s' hs'
  have hint := (GlobalTheory.unifPre_genericFibre_surjective_appTop_and_isIntegral hLaws.globalFns V _ _ _ _
    P.U.toUnifPre).2
  have e : s'' = s' := by
    refine SecOps.sec_ext (sec_ext_val P.U.LG.isLB fun y J hJ => ?_)
    have hm : ∀ m : ℕ, 4 ≤ m → sval s'' (𝟙 _) y J ^ m = sval s' (𝟙 _) y J ^ m := fun m hm => by
      obtain ⟨τ, hτ⟩ := GlobalTheory.GenericGenerated.exists_secK_isUnit hLaws.ample V _ _ _ _ P.U.toUnifPre m hm _
        (endK (t.act.act a)) y J hJ
      obtain ⟨τ', hτ', hv⟩ := hpow m τ
      obtain ⟨T, hT, -⟩ := (P.U.expand m (by omega)).1 τ
      obtain ⟨T', hT', hTT⟩ := GlobalTheory.T.expansion_commutes_pullback_cmEndo_four_le hLaws V E H t P a N hN hN0 m hm τ T hT τ' hτ'
      have g := GlobalTheory.T.mixed_cross_identity_genericFibre hLaws V E H t P a N hN hN0 1 s F s'' F' hs hs'' hF' m τ T τ' T' hT hT' hTT m 1
        (by ring) y J hJ
      rw [pow_one, pow_one, hv y J hJ] at g
      refine hτ.mul_right_cancel (g.trans ?_)
      rw [hc y J hJ]
      ring
    exact eq_of_pow_four_five (hm 4 le_rfl) (hm 5 (by norm_num))
  exact ⟨F', e ▸ hs'', hF'⟩
end GlobalTheory.PullLevelOne
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
attribute [local instance] Over.cartesianMonoidalCategory
open scoped CategoryTheory.Obj
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.expansion_pullback_sourceLevelOne : Laws → ∀ (V : Type) [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] (E : Type) [Field E] [NumberField E] [NumberField.IsCMField E] (H : Geo.Tor.Host E) (t : Geo.Tor.SAB H (Spec (CommRingCat.of V))) (P : Geo.Tor.PELUnif (maximalIdeal V) t) (a : NumberField.RingOfIntegers E) (N : ℕ), (letI := H.starRing; a * star a = (N : NumberField.RingOfIntegers E)) → 0 < N → letI := H.starRing;  ∀ (s : P.U.SecK 1) (F : Fam P.D.toPre (FractionRing V) 1), P.U.Expands 1 s F → ∀ s' : P.U.SecK (1 * N), IsPullByEnd P.U (t.act.act a) 1 N s s' → ∃ F' : Fam P.D.toPre (FractionRing V) (1 * N), P.U.Expands (1 * N) s' F' ∧ PullAl P.D (FractionRing V) P.oD a 1 N F F' := by
  first | exact @GlobalTheory.PullLevelOne.expands_pull_level_one | exact GlobalTheory.PullLevelOne.expands_pull_level_one | (intros; apply GlobalTheory.PullLevelOne.expands_pull_level_one <;> assumption)
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
attribute [local instance] Over.cartesianMonoidalCategory
open scoped CategoryTheory.Obj
noncomputable section
namespace GlobalTheory.PullExpField
open ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.FieldBaseChange
theorem main : Laws → ∀ (V : Type) [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] (E : Type) [Field E] [NumberField E] [NumberField.IsCMField E] (H : Geo.Tor.Host E) (t : Geo.Tor.SAB H (Spec (CommRingCat.of V))) (P : Geo.Tor.PELUnif (maximalIdeal V) t) (a : NumberField.RingOfIntegers E) (N : ℕ), (letI := H.starRing; a * star a = (N : NumberField.RingOfIntegers E)) → 0 < N → letI := H.starRing;  ∀ k : ℕ, (k = 1 ∨ 4 ≤ k) → ∀ (u : LB.Gen (LB.LinComb P.U.LG.L (K := Fin 2) ![gK, endK (t.act.act a) ≫ gK] ![((k * N : ℕ) : ℤ), -(k : ℤ)])), u.IsGen → LB.Gen.Corr P.U.LG.L _ _ _ _ (LB.pullGen P.U.LG.L _ _ u unitK) (LB.pullGen P.U.LG.L _ _ (GeneratorPullback.powGen P.U.LG.L _ _ P.U.LG.rig (k * (N - 1))) (jK V)) → ∀ (F : Type) [Field F] [Algebra (FractionRing V) F] (σ' : P.U.SecGF F k) (s : Fam P.D.toPre F k), P.U.ExpandsG F k σ' s → ∀ σ'' : P.U.SecGF F (k * N), (∀ (y : (UnifPre.GF (G := t.G) F).left) (J), Geo.Tor.Good P.U.LG.L y J → Geo.Tor.sval σ'' (𝟙 _) y J = Geo.Tor.sval σ' ((TFK (R := V) F) ◁ (Over.pullback (jK V)).map (t.act.act a)).left y J * (Geo.Tor.val u (snd (TFK (R := V) F) ((Over.pullback (jK V)).obj t.G)).left y J).val) → ∃ s'' : Fam P.D.toPre F (k * N), PullAl P.D F P.oD a k N s s'' ∧ P.U.ExpandsG F (k * N) σ'' s'' := by
  intro hL V _ _ _ E _ _ _ H t P a N hN hN0 k hk u hu hc F _ _ σ' s hs σ'' hσ
  letI := H.starRing
  refine of_generic hL P.U P.oD a (t.act.act a) k N (by omega) ?_ u hu hc F σ' s hs σ'' hσ
  rcases hk with rfl | hk
  · exact GlobalTheory.T.expansion_pullback_sourceLevelOne hL V E H t P a N hN hN0
  · exact GlobalTheory.T.expansion_commutes_pullback_cmEndo_four_le hL V E H t P a N hN hN0 k hk
end GlobalTheory.PullExpField
end
end
section
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.DVR.QForm Formalism.MainNotions.ModuliIntegralCharts.H1 Formalism.MainNotions.ModuliIntegralCharts.H1.ExpBijectiveUniformisation Formalism.MainNotions.ModuliIntegralCharts.H1.GSt
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.PowGerm GlobalTheory.PtTie
open ReciprocityTheory.ChartRestriction.G.TB (colM dAct)
namespace GlobalTheory.NormPullExp
theorem main : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l), letI := H.starRing; ∀ (T : CDVR) (io : c.F →+* T.Fr) (y : letI := io.toAlgebra; FrPt Xo c T.Fr) (I : IntData Xo c T io y) (P : PELUnif (maximalIdeal T.V) I.G) (F : Type) [Field F] [Algebra T.Fr F] (xF : Sp F ⟶ Xo.X), xF = spMap (algebraMap T.Fr F) ≫ (letI := io.toAlgebra; y.x) → ∀ (α : 𝓞 E) (N k q : ℕ) (e : k * N = q), α * star α = (N : 𝓞 E) → 0 < N → (k = 1 ∨ 4 ≤ k) → ∀ (σ : P.U.toUnifPre.SecGF F k) (s : LB.Sec (LPow Xo.univ.t.G Xo.univ.t.PP.L (k : ℤ) (ptO Xo xF))) (θ : Fam P.D.toPre F k) (σ₁ : P.U.toUnifPre.SecGF F q) (s₁ : LB.Sec (LPow Xo.univ.t.G Xo.univ.t.PP.L (q : ℤ) (ptO Xo xF))) (θα : Fam P.D.toPre F (k * N)), SecTieF I P F xF k σ s → P.U.toUnifPre.ExpandsG F k σ θ → IsNormPull Xo.univ.t.G Xo.univ.t.PP (Xo.univ.t.act.act α) (q : ℤ) (k : ℤ) s s₁ → SecTieF I P F xF q σ₁ s₁ → PullAl P.D F P.oD α k N θ θα → P.U.toUnifPre.ExpandsG F q σ₁ (PowGerm.famCast (Dp := P.D.toPre) (F := F) e θα) := by
  intro E _ _ _ H Dw l Xo c T io y I P F _ _ xF hx α N k q e hN hN0 hk σ s θ σ₁ s₁ θα ht hθ hn ht₁ hP
  letI := H.starRing
  letI := io.toAlgebra
  subst e
  obtain ⟨α₀, β, hα₀, hc, hβ, htw⟩ := hn
  have hL : Laws := GlobalTheory.firstFiveLaws.1
  have c₁ := I.m1.cart.1
  have c₂ := I.m2.cart.1
  obtain ⟨ψ, ψ₁, ψ₂⟩ : ∃ ψ : pullback I.G.G.hom (jK T.V) ⟶ I.t'.G.left, ψ ≫ I.m2.φ = gK ∧
      ψ ≫ I.t'.G.hom = pullback.snd I.G.G.hom (jK T.V) :=
    ⟨c₂.lift _ _ pullback.condition, c₂.lift_fst _ _ _, c₂.lift_snd _ _ _⟩
  have h0 : eSec I.t'.G ≫ (I.t'.act.act α).left = eSec I.t'.G := by
    unfold eSec
    rw [← Over.comp_left, (I.t'.act.hom α).one_hom]
  have g₁ : endK (I.G.act.act α) ≫ gK = gK ≫ (I.G.act.act α).left := pullback.lift_fst _ _ _
  have hg₁ : (ψ ≫ (I.t'.act.act α).left) ≫ I.m2.φ = endK (I.G.act.act α) ≫ gK := by
    rw [g₁, ← ψ₁, Category.assoc, Category.assoc]
    exact congrArg (ψ ≫ ·) (I.m2.act α)
  have ho : unitK ≫ ψ = eSec I.t'.G := by
    refine c₂.hom_ext ?_ ?_
    · refine (Category.assoc _ _ _).trans ((congrArg (unitK ≫ ·) ψ₁).trans ((pullback.lift_fst _ _ _).trans ?_))
      rw [I.m2.cm.e_comm, I.m2.base]
    · refine (Category.assoc _ _ _).trans ((congrArg (unitK ≫ ·) ψ₂).trans ((pullback.lift_snd _ _ _).trans ?_))
      exact (Over.w η[I.t'.G]).symm
  obtain ⟨u, hu, hu₀, hu₁⟩ := exists_norm Xo.univ.t.PP P.U.LG I.t'.PP ((isGen_iff _).1 I.rig1.1)
    (pgen_cast P.bundle ((isGen_iff _).1 I.rig2.1)) I.m1.cm.e_comm I.m2.cm.e_comm
    ((maps_iff I.w1 _ _ _ _ _ _ _ (rigPull_le _ _ I.m1.cm.e_comm _) (fun _ => rfl)).1 I.rig1.2)
    (pmaps_cast P.bundle ((maps_iff I.w2 _ _ _ _ _ _ _ (rigPull_le _ _ I.m2.cm.e_comm _) (fun _ => rfl)).1 I.rig2.2))
    (I.t'.act.act α).left (Xo.univ.t.act.act α).left (I.m1.act α) h0 ψ gK (endK (I.G.act.act α) ≫ gK) ψ₁ hg₁
    unitK ho ((k * N : ℕ) : ℤ) (k : ℤ) α₀ hα₀ hc
  obtain ⟨s'', hs₁, hs₂⟩ := GlobalTheory.PullExpField.main hL T.V E H I.G P α N hN hN0 k hk u hu
    (corr_of_val P.U.LG.isLB fun z J hJ => by
      rw [val_pull hJ, val_pull hJ, hu₀ _ _ z J hJ, I.m2.base]
      refine Eq.trans ?_ (map_pow _ _ _).symm
      obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN0.ne'
      rw [← zpow_natCast, show ((k * n.succ : ℕ) : ℤ) - k = ((k * (n.succ - 1) : ℕ) : ℤ) by
        rw [Nat.succ_sub_one]; push_cast; ring]
      rfl) F σ θ hθ σ₁ (fun z J₂ hJ₂ => by
      choose J₁ hJ₁ using fun χ : (UnifPre.GF (G := I.G.G) F).left ⟶ _ => exists_chart Xo.univ.t.PP.isLB (χ z)
      choose J' hJ' using fun χ : (UnifPre.GF (G := I.G.G) F).left ⟶ _ => exists_chart I.t'.PP.isLB (χ z)
      have u₁ := hu₁ _ (snd (TFK (R := T.V) F) ((Over.pullback (jK T.V)).obj I.G.G)).left z J₁ J₂ J' hJ₁ hJ₂ hJ'
      have r₂ : ((snd (TFK (R := T.V) F) ((Over.pullback (jK T.V)).obj I.G.G)).left ≫ ψ) ≫ I.m2.φ =
          UnifPre.gFK (G := I.G.G) F := (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ψ₁)
      have r₃ : (fst (TFK (R := T.V) F) ((Over.pullback (jK T.V)).obj I.G.G)).left ≫ spMap (algebraMap T.Fr F) =
          ((snd (TFK (R := T.V) F) ((Over.pullback (jK T.V)).obj I.G.G)).left ≫ ψ) ≫ I.t'.G.hom :=
        ((Over.w (fst (TFK (R := T.V) F) ((Over.pullback (jK T.V)).obj I.G.G))).trans
          (Over.w (snd (TFK (R := T.V) F) ((Over.pullback (jK T.V)).obj I.G.G))).symm).trans
          ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ψ₂)).symm
      have b₁ : ((TFK (R := T.V) F) ◁ (Over.pullback (jK T.V)).map (I.G.act.act α)).left ≫
          (fst (TFK (R := T.V) F) ((Over.pullback (jK T.V)).obj I.G.G)).left =
          (fst (TFK (R := T.V) F) ((Over.pullback (jK T.V)).obj I.G.G)).left := by
        rw [← Over.comp_left, whiskerLeft_fst]
      have b₂ : ((TFK (R := T.V) F) ◁ (Over.pullback (jK T.V)).map (I.G.act.act α)).left ≫ UnifPre.gFK (G := I.G.G) F =
          (((snd (TFK (R := T.V) F) ((Over.pullback (jK T.V)).obj I.G.G)).left ≫ ψ) ≫ (I.t'.act.act α).left) ≫
            I.m2.φ := by
        rw [UnifPre.gFK, ← Category.assoc, ← Over.comp_left, whiskerLeft_snd, Over.comp_left, Category.assoc,
          Category.assoc _ ψ, Category.assoc _ _ I.m2.φ]
        exact congrArg (_ ≫ ·) hg₁.symm
      generalize (snd (TFK (R := T.V) F) ((Over.pullback (jK T.V)).obj I.G.G)).left ≫ ψ = r at u₁ r₂ r₃ b₂
      obtain ⟨zU, z₁, z₂⟩ : ∃ zU : (UnifPre.GF (G := I.G.G) F).left ⟶ (ptO Xo xF ⊗ Xo.univ.t.G).left,
          zU ≫ (fst (ptO Xo xF) Xo.univ.t.G).left =
            (fst (TFK (R := T.V) F) ((Over.pullback (jK T.V)).obj I.G.G)).left ∧
          zU ≫ (snd (ptO Xo xF) Xo.univ.t.G).left = r ≫ I.m1.φ :=
        ⟨pullback.lift (f := xF) (g := Xo.univ.t.G.hom) _ _ (by
          rw [hx, ← Category.assoc, r₃, Category.assoc, Category.assoc, c₁.w]), pullback.lift_fst _ _ _,
          pullback.lift_snd _ _ _⟩
      have z₃ : zU ≫ (fst (ptO Xo xF) Xo.univ.t.G).left ≫ spMap (algebraMap T.Fr F) = r ≫ I.t'.G.hom := by
        rw [← Category.assoc, z₁, r₃]
      have d₁ : (lift (fst (ptO Xo xF) Xo.univ.t.G) (snd (ptO Xo xF) Xo.univ.t.G ≫ Xo.univ.t.act.act α)).left ≫
          (fst (ptO Xo xF) Xo.univ.t.G).left = (fst (ptO Xo xF) Xo.univ.t.G).left := by
        rw [← Over.comp_left, lift_fst]
      have d₂ : (zU ≫ (lift (fst (ptO Xo xF) Xo.univ.t.G) (snd (ptO Xo xF) Xo.univ.t.G ≫ Xo.univ.t.act.act α)).left) ≫
          (snd (ptO Xo xF) Xo.univ.t.G).left = (r ≫ (I.t'.act.act α).left) ≫ I.m1.φ := by
        rw [Category.assoc, ← Over.comp_left, lift_snd, Over.comp_left, ← Category.assoc, z₂, Category.assoc,
          Category.assoc]
        exact congrArg (r ≫ ·) (I.m1.act α).symm
      have t₁ := ht₁.2 _ r (𝟙 _) zU ((Category.id_comp _).trans r₂.symm) z₂ ((Category.id_comp _).trans z₁.symm) z₃
        z J₁ J₂ (J' r) hJ₁ hJ₂ (hJ' r)
      have t₂ := ht.2 _ (r ≫ (I.t'.act.act α).left) _ _ b₂ d₂ (by rw [b₁, Category.assoc, d₁, z₁])
        (by rw [Category.assoc, ← Category.assoc _ (fst (ptO Xo xF) Xo.univ.t.G).left, d₁, z₃, Category.assoc, Over.w])
        z J₁ J₂ (J' _) hJ₁ hJ₂ (hJ' _)
      have t₃ := twist_val htw zU z hJ₁
      rw [val_corr hJ₁ hβ zU, val_pull hJ₁, z₂] at t₃
      exact final_alg _ _ _ _ _ _ _ _ _ _ _ _ t₁ t₂ t₃ u₁)
  obtain ⟨π, -, hπ⟩ := GlobalTheory.PullLin.exists_pull_linearMap hL T.V P.D F (𝓞 E) P.oD H.w0 P.w0 α N k hN0 (by omega) hN
  rw [(hπ _ _).1 hP, ← (hπ _ _).1 hs₁]
  exact hs₂
end GlobalTheory.NormPullExp
end
end
section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.DVR.QForm Formalism.MainNotions.ModuliIntegralCharts.H1 Formalism.MainNotions.ModuliIntegralCharts.H1.ExpBijectiveUniformisation Formalism.MainNotions.ModuliIntegralCharts.H1.GSt
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.PowGerm GlobalTheory.PtTie
open ReciprocityTheory.ChartRestriction.G.TB (colM dAct)
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.normalisedPullback_section_expands_family : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l), letI := H.starRing; ∀ (T : CDVR) (io : c.F →+* T.Fr) (y : letI := io.toAlgebra; FrPt Xo c T.Fr) (I : IntData Xo c T io y) (P : PELUnif (maximalIdeal T.V) I.G) (F : Type) [Field F] [Algebra T.Fr F] (xF : Sp F ⟶ Xo.X), xF = spMap (algebraMap T.Fr F) ≫ (letI := io.toAlgebra; y.x) → ∀ (α : 𝓞 E) (N k q : ℕ) (e : k * N = q), α * star α = (N : 𝓞 E) → 0 < N → (k = 1 ∨ 4 ≤ k) → ∀ (σ : P.U.toUnifPre.SecGF F k) (s : LB.Sec (LPow Xo.univ.t.G Xo.univ.t.PP.L (k : ℤ) (ptO Xo xF))) (θ : Fam P.D.toPre F k) (σ₁ : P.U.toUnifPre.SecGF F q) (s₁ : LB.Sec (LPow Xo.univ.t.G Xo.univ.t.PP.L (q : ℤ) (ptO Xo xF))) (θα : Fam P.D.toPre F (k * N)), SecTieF I P F xF k σ s → P.U.toUnifPre.ExpandsG F k σ θ → IsNormPull Xo.univ.t.G Xo.univ.t.PP (Xo.univ.t.act.act α) (q : ℤ) (k : ℤ) s s₁ → SecTieF I P F xF q σ₁ s₁ → PullAl P.D F P.oD α k N θ θα → P.U.toUnifPre.ExpandsG F q σ₁ (PowGerm.famCast (Dp := P.D.toPre) (F := F) e θα) := by
  first | exact @GlobalTheory.NormPullExp.main | exact GlobalTheory.NormPullExp.main | (intros; apply GlobalTheory.NormPullExp.main <;> assumption)
end
section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.PtTie
open ReciprocityTheory.ChartRestriction.G.TB (dAct dLin)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.PlaceInt
open ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.DVR.QForm
namespace GlobalTheory.NuPull
theorem nuGe_zero_of_pulls : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) (T : CDVR) (io : c.F →+* T.Fr) (y : IntFr Xo c T io) (I : IntData Xo c T io y.1) (P : PELUnif (maximalIdeal T.V) I.G), P.TorsionIso → ∀ (ϖ : T.V), Irreducible ϖ → ∀ (Q : P.D.toPre.X → ℤ), IsQ P.D.toPre ϖ Q → ∀ (F : Type) [Field F] [IsAlgClosed F] [Algebra T.Fr F] [Algebra T.V F] [IsScalarTower T.V T.Fr F] (v : AddValuation F (WithTop ℚ)), ValOver ϖ F v → ∀ (xF : Sp F ⟶ Xo.X) (h : ptO Xo xF ⟶ ptO Xo (xOf y)), h.left = spMap (algebraMap T.Fr F) → ∀ (k N k' : ℕ) (a : 𝓞 E) (hh : SecN Xo xF k) (hh' : SecN Xo xF k'), (k = 1 ∨ 4 ≤ k) → 0 < N → a * H.bar a = (N : 𝓞 E) → k' = k * N → Pulls Xo a hh hh' → (∀ σ s, SecTieF I P F xF k σ hh → P.U.toUnifPre.ExpandsG F k σ s → NuGe P.D Q F v k s 0) → (∀ σ s, SecTieF I P F xF k' σ hh' → P.U.toUnifPre.ExpandsG F k' σ s → NuGe P.D Q F v k' s 0) := by
  intro E _ _ _ H Dw l Xo c T io y I P hT ϖ hϖ Q hQ F _ _ _ _ _ v hv xF h hl k N k' a hh hh' hk hN ha e hP h0 σ' s' ht' hs'
  letI := H.starRing
  subst e
  have hL : Laws := GlobalTheory.firstFiveLaws.1
  have hk₁ : 1 ≤ k := by omega
  have ha' : a * star a = (N : 𝓞 E) := ha
  have hex := GlobalTheory.T.existsUnique_compatibleSection_expansion_integralFramedPoint E H Dw l Xo c T io y I P hT ϖ hϖ Q hQ F v hv xF h hl
  obtain ⟨⟨σ, hσ, -⟩, hu⟩ := hex k hk₁ hh
  obtain ⟨s, hs, -⟩ := hu σ hσ
  obtain ⟨uΨ, huΨ, -, -⟩ := P.w0
  have hLB : P.D.toPre.P.L.IsLB := P.D.toPre.P.isLB
  obtain ⟨s'', hs''⟩ := exists_pullAl P.D F hLB P.oD H.w0 uΨ huΨ a N ha' hN k s
    (pullSecs_fe' P.D F hL.globalFns hLB P.oD H.w0 P.w0 uΨ huΨ a N ha' hN k s)
  have hE := GlobalTheory.T.normalisedPullback_section_expands_family E H Dw l Xo c T io y.1 I P F xF hσ.1 a N k (k * N) rfl ha' hN hk σ hh s σ' hh' s''
    hσ hs hP ht' hs''
  obtain rfl : s' = s'' := ((hex (k * N) (Nat.mul_pos hk₁ hN) hh').2 σ' ht').unique hs' hE
  exact (GlobalTheory.twisting_statements_of_laws hL GlobalTheory.twistBaseChange).2.2 T.V ϖ hϖ P.D Q hQ F v hv (𝓞 E) P.oD H.w0 P.w0
    a N hN ha' (by rw [_root_.mul_comm]; exact ha') k hk₁ s s' hs'' 0 (h0 σ s hσ hs)
end GlobalTheory.NuPull
end
section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.PtTie
open ReciprocityTheory.ChartRestriction.G.TB (dAct dLin)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.PlaceInt
open ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.DVR.QForm
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.normalised_pullback_section_nu_nonneg : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) (T : CDVR) (io : c.F →+* T.Fr) (y : IntFr Xo c T io) (I : IntData Xo c T io y.1) (P : PELUnif (maximalIdeal T.V) I.G), P.TorsionIso → ∀ (ϖ : T.V), Irreducible ϖ → ∀ (Q : P.D.toPre.X → ℤ), IsQ P.D.toPre ϖ Q → ∀ (F : Type) [Field F] [IsAlgClosed F] [Algebra T.Fr F] [Algebra T.V F] [IsScalarTower T.V T.Fr F] (v : AddValuation F (WithTop ℚ)), ValOver ϖ F v → ∀ (xF : Sp F ⟶ Xo.X) (h : ptO Xo xF ⟶ ptO Xo (xOf y)), h.left = spMap (algebraMap T.Fr F) → ∀ (k N k' : ℕ) (a : 𝓞 E) (hh : SecN Xo xF k) (hh' : SecN Xo xF k'), (k = 1 ∨ 4 ≤ k) → 0 < N → a * H.bar a = (N : 𝓞 E) → k' = k * N → Pulls Xo a hh hh' → (∀ σ s, SecTieF I P F xF k σ hh → P.U.toUnifPre.ExpandsG F k σ s → NuGe P.D Q F v k s 0) → (∀ σ s, SecTieF I P F xF k' σ hh' → P.U.toUnifPre.ExpandsG F k' σ s → NuGe P.D Q F v k' s 0) := by
  first | exact @GlobalTheory.NuPull.nuGe_zero_of_pulls | exact GlobalTheory.NuPull.nuGe_zero_of_pulls | (intros; apply GlobalTheory.NuPull.nuGe_zero_of_pulls <;> assumption)
end
section
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
namespace GlobalTheory.ConstFam
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open GlobalTheory.FieldBaseChange
variable {X X' Y Y' Z : Scheme.{0}}
variable {L : LB X} {L' : LB X'} {F : X' ⟶ X} {K : Type} [Fintype K]
variable {w : LB.Iso L' (L.pull F)} {φ' : K → (Y' ⟶ X')} {φ : K → (Y ⟶ X)} {ε : K → ℤ} {h : Y' ⟶ Y}
end GlobalTheory.ConstFam
end
end
section
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.DVR.QForm Formalism.MainNotions.ModuliIntegralCharts.H1 Formalism.MainNotions.ModuliIntegralCharts.H1.ExpBijectiveUniformisation Formalism.MainNotions.ModuliIntegralCharts.H1.GSt
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.PowGerm GlobalTheory.PtTie
open ReciprocityTheory.ChartRestriction.G.TB (colM dAct)
namespace GlobalTheory.SymActExpansion
theorem exists_root_of_unity (hL : Laws) {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    {D : DegData V (maximalIdeal V)} {A : PolAV (Spec (CommRingCat.of (FractionRing V)))}
    {G : Over (Spec (CommRingCat.of V))} [GrpObj G] [IsCommMonObj G] (U : Unif (maximalIdeal V) D A G)
    {F : Type} [Field F] [Algebra (FractionRing V) F] {k : ℕ} (hk : 1 ≤ k)
    {W : LB.Iso (A.L.pull U.gen.hom.left) (U.LG.L.pull (pullback.fst G.hom (jK V)))} (hW : W.IsGen)
    (θ : ThetaGrp A.A A.L (k : ℤ) (TFK (R := V) F)) {p : QkPt D.toPre F k} (hp : QkToAkU U.toUnifPre F k p θ.pt)
    (hc : LB.Gen.Corr A.L _ _ _ _ (Out.powGen A.A A.L (k : ℤ) θ k) (LB.oneGen A.L))
    {t t' : LB.Sec (LPow A.A A.L (k : ℤ) (TFK (R := V) F))} {s s₀ s₁ : Fam D.toPre F k}
    (hs : U.ExpandsF F k W t s) (hact : IsActOf A.A A.L (k : ℤ) θ t t')
    {w : LB.Gen (LB.LinComb D.toPre.P.L (DegPre.lineφ D.toPre F p.g.b) (DegPre.lineε k))} (hw : w.IsGen) {ζ : F}
    (hf : FinOrd D F k p w ζ) (r₀ : PhiRel D.toPre F k p w s s₀) (r₁ : Fam.IsSmul D.toPre F ζ s₀ s₁) :
    ∃ (u : F) (s' : Fam D.toPre F k), (∃ m : ℕ, 0 < m ∧ u ^ m = 1) ∧ Fam.IsSmul D.toPre F u s₁ s' ∧
      U.ExpandsF F k W t' s' := by
  obtain ⟨hx, hp⟩ := hp W hW
  obtain ⟨w₀, hw₀, hΦθ⟩ := hp θ rfl
  obtain ⟨hB₁, hB₂⟩ := expansion_bijective_over_fields hL.globalFns V (maximalIdeal V) D A G U F k hk W hW
  obtain ⟨Φ₀, hΦ⟩ := phiFun_of hL V (maximalIdeal V) D F k hk p w₀ hw₀
  obtain ⟨Φ, hΦw⟩ := phiFun_of hL V (maximalIdeal V) D F k hk p w hw
  choose act hact' using fun x : LB.Sec (LPow A.A A.L (k : ℤ) (TFK (R := V) F)) =>
    (VVRank.exists_isTwistPull A.A A.isLB θ.isGen x : ∃ y, IsActOf A.A A.L (k : ℤ) θ x y)
  have key : ∀ i : ℕ, U.ExpandsF F k W (act^[i] t) (((Φ₀ : Module.End F (Fam D.toPre F k)) ^ i) s) := by
    intro i
    induction i with
    | zero => exact hs
    | succ i ih =>
      obtain ⟨s₁, hs₁, -⟩ := hB₁ (act^[i + 1] t)
      have h₁ := (hΦ _ _).1 (hΦθ _ _ _ _ ih hs₁ (by rw [Function.iterate_succ_apply']; exact hact' _))
      rw [pow_succ', Module.End.mul_apply, ← h₁]; exact hs₁
  have hcyc := thetaGrp_act_iterate_eq_of_pow_eq_one _ A.A A.L A.isLB (k : ℤ) _ θ k hx hc
    (fun i => act^[i.val] t) (fun i => by
      show IsActOf _ _ _ _ (act^[i.val] t) (act^[i.val + 1] t)
      rw [Function.iterate_succ_apply']; exact hact' _)
  have he : act^[k] t = t := by
    have ext : ∀ a b : LB.Sec (LPow A.A A.L (k : ℤ) (TFK (R := V) F)), (∀ j, a.f j = b.f j) → a = b := by
      rintro ⟨a, _⟩ ⟨b, _⟩ h
      obtain rfl : a = b := funext h
      rfl
    exact ext _ _ hcyc
  have h₅ := key k
  rw [he] at h₅
  have h₆ : ((Φ₀ : Module.End F (Fam D.toPre F k)) ^ k) s = s := (hB₁ t).unique h₅ hs
  obtain ⟨s', hs', -⟩ := hB₁ t'
  obtain rfl : s' = Φ₀ s := (hΦ _ _).1 (hΦθ _ _ _ _ hs hs' hact)
  obtain rfl : s₀ = Φ s := (hΦw _ _).1 r₀
  obtain rfl : s₁ = ζ • Φ s := (DVR.isSmul_iff _ _ _).1 r₁
  obtain ⟨M, hM, hζ⟩ := (ThetaFinOrd.finOrd_iff p w ζ Φ hΦw).1 hf
  obtain ⟨c, rfl⟩ := ThetaFinOrd.exists_scalar hL.globalFns p w₀ w hw₀ hw Φ₀ Φ (fun _ => (hΦ _ _).2 rfl)
    (fun _ => (hΦw _ _).2 rfl)
  by_cases h0 : s = 0
  · refine ⟨1, _, ⟨1, one_pos, one_pow _⟩, (DVR.isSmul_iff _ _ _).2 ?_, hs'⟩
    simp [h0]
  have a₁ : ∀ n : ℕ, (((c • Φ : Module.End F (Fam D.toPre F k)) ^ k) ^ n) s = s := fun n => by
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ, Module.End.mul_apply, h₆, ih]
  have a₂ : ((ζ • Φ : Module.End F (Fam D.toPre F k)) ^ (k * M)) s = s := by
    rw [mul_comm k M, pow_mul, hζ, one_pow]; rfl
  have a₃ := a₁ M
  rw [← pow_mul] at a₃
  rw [smul_pow, LinearMap.smul_apply] at a₂ a₃
  have hkM : 0 < k * M := Nat.mul_pos hk hM
  have hζ0 : ζ ≠ 0 := by
    rintro rfl
    rw [zero_pow hkM.ne', zero_smul] at a₂
    exact h0 a₂.symm
  have hv : ((Φ : Module.End F (Fam D.toPre F k)) ^ (k * M)) s ≠ 0 := fun e => by
    rw [e, smul_zero] at a₂
    exact h0 a₂.symm
  have a₄ : c ^ (k * M) = ζ ^ (k * M) := smul_left_injective F hv (a₃.trans a₂.symm)
  refine ⟨c / ζ, _, ⟨k * M, hkM, by rw [div_pow, a₄, div_self (pow_ne_zero _ hζ0)]⟩,
    (DVR.isSmul_iff _ _ _).2 ?_, hs'⟩
  rw [smul_smul, div_mul_cancel₀ _ hζ0, LinearMap.smul_apply]
end GlobalTheory.SymActExpansion
end
end
section
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.DVR.QForm Formalism.MainNotions.ModuliIntegralCharts.H1 Formalism.MainNotions.ModuliIntegralCharts.H1.ExpBijectiveUniformisation Formalism.MainNotions.ModuliIntegralCharts.H1.GSt
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.PowGerm GlobalTheory.PtTie
open ReciprocityTheory.ChartRestriction.G.TB (colM dAct)
namespace GlobalTheory.SymActExpansion
open scoped CategoryTheory.Obj
theorem exists_expandsG_of_isSymAct : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l), letI := H.starRing; ∀ (T : CDVR) (io : c.F →+* T.Fr) (y : letI := io.toAlgebra; FrPt Xo c T.Fr) (I : IntData Xo c T io y) (P : PELUnif (maximalIdeal T.V) I.G) (F : Type) [Field F] [IsAlgClosed F] [Algebra T.Fr F] (xF : Sp F ⟶ Xo.X), xF = spMap (algebraMap T.Fr F) ≫ (letI := io.toAlgebra; y.x) → ∀ (q : ℕ), 1 ≤ q → ∀ (σ σ' : P.U.toUnifPre.SecGF F q) (hh hh' : LB.Sec (LPow Xo.univ.t.G Xo.univ.t.PP.L (q : ℤ) (ptO Xo xF))) (s t₀ t : Fam P.D.toPre F q) (x : TFK (R := T.V) F ⟶ P.A.A) (b : ptO Xo xF ⟶ Xo.univ.t.G) (p : QkPt P.D.toPre F q) (w : LB.Gen (LB.LinComb P.D.toPre.P.L (DegPre.lineφ P.D.toPre F p.g.b) (DegPre.lineε q))) (ζ : F), SecTieF I P F xF q σ hh → SecTieF I P F xF q σ' hh' → P.U.toUnifPre.ExpandsG F q σ s → IsSymAct Xo.univ.t.G Xo.univ.t.PP q b hh hh' → PtTieF I P F xF x b → P.ToA F q p x → w.IsGen → FinOrd P.D F q p w ζ → PhiRel P.D.toPre F q p w s t₀ → Fam.IsSmul P.D.toPre F ζ t₀ t → ∃ (u : F) (t' : Fam P.D.toPre F q), (∃ m : ℕ, 0 < m ∧ u ^ m = 1) ∧ Fam.IsSmul P.D.toPre F u t t' ∧ P.U.toUnifPre.ExpandsG F q σ' t' := by
  intro E _ _ _ H Dw l Xo c T io y I P F _ _ _ xF hxF q hq σ σ' hh hh' s t₀ t x b p w ζ tσ tσ' hσ
    ⟨_, U, hU, hUa⟩ ⟨r, hr, hr1, hr2⟩ hp hw hf r₀ r₁
  letI := H.starRing
  letI := io.toAlgebra
  have hL : Laws := abelianSchemeLaws_all.1
  have := P.U.gen_hom
  have := P.A.isAb.comm
  have gpG : IsGrpPullback P.A.A I.G.G (jK T.V) (P.U.gen.inv.left ≫ pullback.fst I.G.G.hom (jK T.V)) := by
    have : IsMonHom P.U.gen.symm.hom := by show IsMonHom P.U.gen.inv; infer_instance
    exact ((isGrpPullback_of_iso P.U.gen.symm).comp (isGrpPullback_pullback I.G.G (jK T.V))).congr
      (Category.id_comp _) rfl
  obtain ⟨e, he, eφ⟩ := grpPullback_iso gpG I.m2.cart
  have gp : IsGrpPullback P.A.A Xo.univ.t.G y.x (e.hom.left ≫ I.m1.φ) :=
    ((isGrpPullback_of_iso e).comp I.m1.cart).congr (Category.id_comp _) rfl
  have i₁ : P.U.gen.inv.left ≫ P.U.gen.hom.left = 𝟙 _ := by rw [← Over.comp_left, Iso.inv_hom_id, Over.id_left]
  have i₂ : P.U.gen.hom.left ≫ P.U.gen.inv.left = 𝟙 _ := by rw [← Over.comp_left, Iso.hom_inv_id, Over.id_left]
  have h₀ := Xo.univ.t.PP.isLB
  obtain ⟨W, ω, hW, hω, rel⟩ := exists_isos h₀ I.t'.PP.isLB P.U.LG.isLB P.A.isLB I.rig1.1
    (isoCast_isGen (congrArg RigLB.L P.bundle).symm _ I.rig2.1) i₁ i₂ eφ P.U.ext
  have hr' : r = x.left ≫ e.hom.left := by
    refine I.m2.cart.1.hom_ext ?_ ?_
    · rw [Category.assoc, eφ]
      exact hr2.trans (by rw [Over.comp_left, Category.assoc])
    · rw [Category.assoc, Over.w, Over.w]
      exact hr
  have hx : (𝟙 (Sp F) : (TFK (R := T.V) F).left ⟶ (ptO Xo xF).left) ≫ b.left = x.left ≫ e.hom.left ≫ I.m1.φ := by
    rw [← Category.assoc, ← hr', hr1]
    exact Category.id_comp _
  have hb := TranslMove.base_comm gp (T := TFK (R := T.V) F) (T₀ := ptO Xo xF) (τ := 𝟙 (Sp F)) (x := x) (x₀ := b) hx
  obtain ⟨Ψ, h₁, h₂⟩ : ∃ Ψ : (TFK (R := T.V) F ⊗ P.A.A).left ⟶ (ptO Xo xF ⊗ Xo.univ.t.G).left,
      Ψ ≫ (fst _ Xo.univ.t.G).left = (fst _ P.A.A).left ≫ 𝟙 (Sp F) ∧
        Ψ ≫ (snd _ Xo.univ.t.G).left = (snd _ P.A.A).left ≫ e.hom.left ≫ I.m1.φ :=
    ⟨pullback.lift ((fst _ P.A.A).left ≫ 𝟙 (Sp F)) ((snd _ P.A.A).left ≫ e.hom.left ≫ I.m1.φ) (by
      rw [Category.assoc, Category.assoc, hb, gp.1.w, ← Category.assoc, ← Category.assoc, Over.w, Over.w]),
      pullback.lift_fst _ _ _, pullback.lift_snd _ _ _⟩
  obtain ⟨θ, hθ, a⟩ := TranslMove.exists_symLift gp (T := TFK (R := T.V) F) (T₀ := ptO Xo xF) (τ := 𝟙 (Sp F)) h₀ P.A.isLB hω h₁ h₂
    (fun θ => TranslMove.pt_pow_eq_one hL.kerPow P.A q rfl θ) hx hU
  obtain ⟨t₁, R₁⟩ : ∃ t₁ : LB.Sec (LPow P.A.A P.A.L (q : ℤ) (TFK (R := T.V) F)), TranslMove.SecRel ω Ψ hh t₁ := by
    obtain ⟨s, hs⟩ := ConstFam.exists_secThrough (φ' := fun _ : Fin 1 => (snd (TFK (R := T.V) F) P.A.A).left)
      (φ := fun _ => (snd (ptO Xo xF) Xo.univ.t.G).left) (ε := fun _ => (q : ℤ)) hω h₀ P.A.isLB (fun _ => h₂.symm) hh
    refine ⟨s, fun Z r z J J' hJ hJ' => (hs.sval (fun _ => h₂.symm) r hJ hJ').trans ?_⟩
    rw [Fin.prod_univ_one]
    rfl
  obtain ⟨t₂, act, R₂⟩ := a _ _ _ hUa R₁
  have g₁ : (P.U.genF F).left ≫ (snd (TFK (R := T.V) F) P.A.A).left =
      (snd (TFK (R := T.V) F) ((Over.pullback (jK T.V)).obj I.G.G)).left ≫ P.U.gen.hom.left := by
    rw [← Over.comp_left, lift_snd, Over.comp_left]
  have g₂ : (P.U.genF F).left ≫ (fst (TFK (R := T.V) F) P.A.A).left =
      (fst (TFK (R := T.V) F) ((Over.pullback (jK T.V)).obj I.G.G)).left := by
    rw [← Over.comp_left, lift_fst]
  have key : ∀ (σ : P.U.toUnifPre.SecGF F q) (hh : LB.Sec (LPow Xo.univ.t.G Xo.univ.t.PP.L (q : ℤ) (ptO Xo xF)))
      (t : LB.Sec (LPow P.A.A P.A.L (q : ℤ) (TFK (R := T.V) F))), SecTieF I P F xF q σ hh →
      TranslMove.SecRel ω Ψ hh t → GeneratorPullback.IsoRelM P.A.L P.U.LG.L P.U.gen.hom.left (pullback.fst I.G.G.hom (jK T.V)) W
        (snd (TFK (R := T.V) F) ((Over.pullback (jK T.V)).obj I.G.G)).left q
        (snd (TFK (R := T.V) F) P.A.A).left (P.U.genF F).left t
        (UnifPre.gFK (R := T.V) (G := I.G.G) F) (𝟙 _) σ := by
    intro σ hh t tσ R
    refine BoxExpansion.isoRel_of_val P.A.isLB P.U.LG.isLB g₁ (Category.id_comp _) fun z JA JG hJA hJG => ?_
    obtain ⟨J₀, hJ₀⟩ := TranslMove.exists_good_pt h₀ z
    obtain ⟨J', hJ'⟩ := TranslMove.exists_good_pt I.t'.PP.isLB z
    obtain ⟨m, hm⟩ : ∃ m, m = (snd (TFK (R := T.V) F) ((Over.pullback (jK T.V)).obj I.G.G)).left := ⟨_, rfl⟩
    have c₂ : ((m ≫ P.U.gen.hom.left) ≫ e.hom.left) ≫ I.m2.φ = m ≫ pullback.fst I.G.G.hom (jK T.V) := by
      rw [Category.assoc, eφ, Category.assoc, ← Category.assoc P.U.gen.hom.left, i₂, Category.id_comp]
    have a₁ := tσ.2 _ ((m ≫ P.U.gen.hom.left) ≫ e.hom.left) (𝟙 _) ((P.U.genF F).left ≫ Ψ)
      (by rw [c₂, hm, Category.id_comp])
      (by rw [Category.assoc, h₂, ← Category.assoc, g₁, hm]; simp only [Category.assoc])
      (by rw [Category.assoc, h₁, ← Category.assoc, g₂, Category.id_comp]; exact (Category.comp_id _).symm)
      (by
        rw [← Category.assoc, Category.assoc _ Ψ, h₁, ← Category.assoc, g₂, Category.assoc _ e.hom.left, Over.w,
          Category.assoc m, Over.w, hm, Over.w]
        exact (congrArg (· ≫ _) (Category.comp_id _)).trans (Over.w (fst (TFK (R := T.V) F) _)))
      z J₀ JG (J' ((m ≫ P.U.gen.hom.left) ≫ e.hom.left)) hJ₀ hJG (hJ' _)
    have a₂ := R _ (P.U.genF F).left z J₀ JA hJ₀ hJA
    have a₃ := rel _ m z (J₀ (((m ≫ P.U.gen.hom.left) ≫ e.hom.left) ≫ I.m1.φ))
      (J' ((m ≫ P.U.gen.hom.left) ≫ e.hom.left)) (JG (((m ≫ P.U.gen.hom.left) ≫ e.hom.left) ≫ I.m2.φ))
      (JA (m ≫ P.U.gen.hom.left)) (hJ₀ (((m ≫ P.U.gen.hom.left) ≫ e.hom.left) ≫ I.m1.φ))
      (hJ' ((m ≫ P.U.gen.hom.left) ≫ e.hom.left)) (hJG (((m ≫ P.U.gen.hom.left) ≫ e.hom.left) ≫ I.m2.φ))
      (hJA (m ≫ P.U.gen.hom.left))
    rw [g₁, ← hm, TranslMove.wv, ← Category.assoc _ e.hom.left, zpow_natCast] at a₂
    rw [← hm, ← c₂]
    have alg : ∀ {S : Type} [CommRing S] (n : ℕ) (o w₂ W w₁ : Sˣ) (s h t : S), o * w₂ = W * w₁ →
        h = (o ^ n).val * t → s * w₁.val ^ n = h * w₂.val ^ n → s = (W ^ n).val * t := by
      intro S _ n o w₂ W w₁ s h t e₁ e₂ e₃
      refine (Units.mul_left_inj (w₁ ^ n)).1 ?_
      rw [mul_right_comm, ← Units.val_mul, ← mul_pow, ← e₁, mul_pow, Units.val_mul, mul_right_comm, ← e₂,
        Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, e₃]
    exact alg q _ _ _ _ _ _ _ a₃ a₂ a₁
  obtain ⟨u, s', hu, hs, σ'', k₁, k₂⟩ := exists_root_of_unity hL P.U hq hW θ (hθ.pt_eq ▸ hp) hθ.pow_eq
    ⟨σ, key σ hh t₁ tσ R₁, hσ⟩ act hw hf r₀ r₁
  obtain rfl : σ' = σ'' := FieldBaseChange.sec_ext' P.U.LG.isLB fun z JG hJG => by
    obtain ⟨JA, hJA⟩ := TranslMove.exists_good_pt P.A.isLB z
    have a₁ := BoxExpansion.isoRel_val (key σ' hh' t₂ tσ' R₂) (𝟙 _) z hJA hJG
    have a₂ := BoxExpansion.isoRel_val k₁ (𝟙 _) z hJA hJG
    have := a₁.trans a₂.symm
    rwa [Category.id_comp] at this
  exact ⟨u, s', hu, hs, k₂⟩
end GlobalTheory.SymActExpansion
end
end
section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.DVR.QForm Formalism.MainNotions.ModuliIntegralCharts.H1 Formalism.MainNotions.ModuliIntegralCharts.H1.ExpBijectiveUniformisation Formalism.MainNotions.ModuliIntegralCharts.H1.GSt
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.PowGerm GlobalTheory.PtTie
open ReciprocityTheory.ChartRestriction.G.TB (colM dAct)
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.symmetric_lift_acts_root_of_unity_on_expansions : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l), letI := H.starRing; ∀ (T : CDVR) (io : c.F →+* T.Fr) (y : letI := io.toAlgebra; FrPt Xo c T.Fr) (I : IntData Xo c T io y) (P : PELUnif (maximalIdeal T.V) I.G) (F : Type) [Field F] [IsAlgClosed F] [Algebra T.Fr F] (xF : Sp F ⟶ Xo.X), xF = spMap (algebraMap T.Fr F) ≫ (letI := io.toAlgebra; y.x) → ∀ (q : ℕ), 1 ≤ q → ∀ (σ σ' : P.U.toUnifPre.SecGF F q) (hh hh' : LB.Sec (LPow Xo.univ.t.G Xo.univ.t.PP.L (q : ℤ) (ptO Xo xF))) (s t₀ t : Fam P.D.toPre F q) (x : TFK (R := T.V) F ⟶ P.A.A) (b : ptO Xo xF ⟶ Xo.univ.t.G) (p : QkPt P.D.toPre F q) (w : LB.Gen (LB.LinComb P.D.toPre.P.L (DegPre.lineφ P.D.toPre F p.g.b) (DegPre.lineε q))) (ζ : F), SecTieF I P F xF q σ hh → SecTieF I P F xF q σ' hh' → P.U.toUnifPre.ExpandsG F q σ s → IsSymAct Xo.univ.t.G Xo.univ.t.PP q b hh hh' → PtTieF I P F xF x b → P.ToA F q p x → w.IsGen → FinOrd P.D F q p w ζ → PhiRel P.D.toPre F q p w s t₀ → Fam.IsSmul P.D.toPre F ζ t₀ t → ∃ (u : F) (t' : Fam P.D.toPre F q), (∃ m : ℕ, 0 < m ∧ u ^ m = 1) ∧ Fam.IsSmul P.D.toPre F u t t' ∧ P.U.toUnifPre.ExpandsG F q σ' t' := by
  first | exact @GlobalTheory.SymActExpansion.exists_expandsG_of_isSymAct | exact GlobalTheory.SymActExpansion.exists_expandsG_of_isSymAct | (intros; apply GlobalTheory.SymActExpansion.exists_expandsG_of_isSymAct <;> assumption)
end
section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.PtTie
open ReciprocityTheory.ChartRestriction.G.TB (dAct dLin)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.PlaceInt
open ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.DVR.QForm
namespace GlobalTheory.PlaceInt
theorem nuGe_zero_of_moves : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) (T : CDVR) (io : c.F →+* T.Fr) (y : IntFr Xo c T io) (I : IntData Xo c T io y.1) (P : PELUnif (maximalIdeal T.V) I.G), P.TorsionIso → ∀ (ϖ : T.V), Irreducible ϖ → ∀ (Q : P.D.toPre.X → ℤ), IsQ P.D.toPre ϖ Q → ∀ (F : Type) [Field F] [IsAlgClosed F] [Algebra T.Fr F] [Algebra T.V F] [IsScalarTower T.V T.Fr F] (v : AddValuation F (WithTop ℚ)), ValOver ϖ F v → ∀ (xF : Sp F ⟶ Xo.X) (h : ptO Xo xF ⟶ ptO Xo (xOf y)), h.left = spMap (algebraMap T.Fr F) → ∀ (k : ℕ) (b : ptO Xo xF ⟶ Xo.univ.t.G) (hh hh' : SecN Xo xF k), 1 ≤ k → Moves Xo b hh hh' → (∀ σ s, SecTieF I P F xF k σ hh → P.U.toUnifPre.ExpandsG F k σ s → NuGe P.D Q F v k s 0) → (∀ σ s, SecTieF I P F xF k σ hh' → P.U.toUnifPre.ExpandsG F k σ s → NuGe P.D Q F v k s 0) := by
  intro E _ _ _ H Dw l Xo c T io y I P hT ϖ hϖ Q hQ F _ _ _ _ _ v hv xF h hl k b hh hh' hk hmv hν σ' s' hσ' hs'
  have hL : Laws := GlobalTheory.firstFiveLaws.1
  have h3 : FiniteOrderValuationInvariance := (GlobalTheory.twisting_statements_of_laws hL GlobalTheory.twistBaseChange).2.1
  have hx := hσ'.base
  obtain ⟨⟨σ, hσ, -⟩, hex⟩ := GlobalTheory.T.existsUnique_compatibleSection_expansion_integralFramedPoint E H Dw l Xo c T io y I P hT ϖ hϖ Q hQ F v hv xF h hl k hk hh
  obtain ⟨s, hs, -⟩ := hex σ hσ
  obtain ⟨s₁, -, hu'⟩ := (GlobalTheory.T.existsUnique_compatibleSection_expansion_integralFramedPoint E H Dw l Xo c T io y I P hT ϖ hϖ Q hQ F v hv xF h hl k hk hh').2 σ' hσ'
  obtain ⟨e, he, -⟩ := GlobalTheory.PtTie.exists_mulEquiv_ptTieF E H Dw l Xo c T io y.1 I P F xF hx
  have hxk : (e.symm b) ^ k = 1 := by rw [← map_pow, hmv.1, map_one]
  obtain ⟨f, hf, hsurj, -⟩ := hT F k hk
  obtain ⟨p, hp⟩ := hsurj _ hxk
  obtain ⟨w, hw⟩ : ∃ w : LB.Gen (LB.LinComb P.D.toPre.P.L (DegPre.lineφ P.D.toPre F p.g.b) (DegPre.lineε k)), w.IsGen :=
    ReciprocityTheory.ChartRestriction.G.H1.ClosedPointWeilPower.gen_local_linComb P.D.toPre.P.L P.D.toPre.P.isLB _ _
  obtain ⟨ζ, hζ, hfin⟩ := ReciprocityTheory.ChartRestriction.G.H1.finOrdExists_of_laws hL T.V P.D F k hk p w hw
  obtain ⟨Φ, hΦ⟩ := phiFun_of hL T.V (maximalIdeal T.V) P.D F k hk p w hw
  have h1 : PhiRel P.D.toPre F k p w s (Φ s) := (hΦ _ _).2 rfl
  have h2 : Fam.IsSmul P.D.toPre F ζ (Φ s) (ζ • Φ s) := (ReciprocityTheory.ChartRestriction.G.DVR.isSmul_iff _ _ _).2 rfl
  obtain ⟨u, t', ⟨m, hm, hum⟩, hut, ht'⟩ := GlobalTheory.T.symmetric_lift_acts_root_of_unity_on_expansions E H Dw l Xo c T io y.1 I P F xF hx k hk σ σ' hh hh' s (Φ s) (ζ • Φ s)
    (e.symm b) b p w ζ hσ hσ' hs hmv ((he _ _).2 (e.apply_symm_apply b).symm) ((hf _ _).2 hp.symm) hw hfin h1 h2
  have h4 := (h3 T.V ϖ hϖ P.D Q hQ F v hv k hk p w hw ζ hζ hfin s _ _ h1 h2 0).1 (hν σ s hσ hs)
  have h5 := NuGe.smul Q (zero_le_val_of_pow_eq_one v hm hum) hut h4
  rw [add_zero] at h5
  rw [hu' s' hs', ← hu' t' ht']
  exact h5
end GlobalTheory.PlaceInt
end
section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.PtTie
open ReciprocityTheory.ChartRestriction.G.TB (dAct dLin)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.PlaceInt
open ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.DVR.QForm
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.symmetric_torsion_translate_section_nu_nonneg : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) (T : CDVR) (io : c.F →+* T.Fr) (y : IntFr Xo c T io) (I : IntData Xo c T io y.1) (P : PELUnif (maximalIdeal T.V) I.G), P.TorsionIso → ∀ (ϖ : T.V), Irreducible ϖ → ∀ (Q : P.D.toPre.X → ℤ), IsQ P.D.toPre ϖ Q → ∀ (F : Type) [Field F] [IsAlgClosed F] [Algebra T.Fr F] [Algebra T.V F] [IsScalarTower T.V T.Fr F] (v : AddValuation F (WithTop ℚ)), ValOver ϖ F v → ∀ (xF : Sp F ⟶ Xo.X) (h : ptO Xo xF ⟶ ptO Xo (xOf y)), h.left = spMap (algebraMap T.Fr F) → ∀ (k : ℕ) (b : ptO Xo xF ⟶ Xo.univ.t.G) (hh hh' : SecN Xo xF k), 1 ≤ k → Moves Xo b hh hh' → (∀ σ s, SecTieF I P F xF k σ hh → P.U.toUnifPre.ExpandsG F k σ s → NuGe P.D Q F v k s 0) → (∀ σ s, SecTieF I P F xF k σ hh' → P.U.toUnifPre.ExpandsG F k σ s → NuGe P.D Q F v k s 0) := by
  first | exact @GlobalTheory.PlaceInt.nuGe_zero_of_moves | exact GlobalTheory.PlaceInt.nuGe_zero_of_moves | (intros; apply GlobalTheory.PlaceInt.nuGe_zero_of_moves <;> assumption)
end
section
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.PtTie
open ReciprocityTheory.ChartRestriction.G.TB (dAct dLin)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.PlaceInt
open ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.DVR.QForm
open ReciprocityTheory.ChartRestriction.G.PullbackSections (endT exists_isPullSec)
namespace GlobalTheory.ReachRegular
set_option maxHeartbeats 1000000
theorem regular_of_reach : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) [StarRing (𝓞 E)], (∀ a : 𝓞 E, star a = H.bar a) → ∀ (T : CDVR) (io : c.F →+* T.Fr) (y : IntFr Xo c T io) (C : IntegralChartA3 Xo c T io y), Good3 C → ∀ (k : ℕ) (F : SecN Xo (xOf y) k), Reach Xo (sOf1 y) k F → Regular C k F := by
  intro E _ _ _ H Dw l Xo c _ _ T io y C hC k F₀ hR
  obtain ⟨-, P, hP⟩ := hC
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible T.V
  have hQ : ∃ Q : P.D.toPre.X → ℤ, IsQ P.D.toPre ϖ Q := by
    choose Q hQ using exists_QVal hϖ P.D
    exact ⟨Q, hQ⟩
  obtain ⟨Q, hQ⟩ := hQ
  have hch : CharZero T.Fr := charZero_of_injective_ringHom io.injective
  obtain ⟨F, _, _, _, _, _, _, v, hv, -⟩ := GlobalTheory.ClosedValuedField.exists_field_over_cdvr T ϖ hϖ hch
  let xF : Sp F ⟶ Xo.X := spMap (algebraMap T.Fr F) ≫ xOf y
  let h : ptO Xo xF ⟶ ptO Xo (xOf y) := Over.homMk (spMap (algebraMap T.Fr F)) rfl
  have hh : h.left = spMap (algebraMap T.Fr F) := rfl
  have main : 1 ≤ k ∧ ∀ G : SecN Xo xF k,
      IsPullSec Xo.univ.t.G Xo.univ.t.PP.L ((k : ℕ) : ℤ) (h ▷ Xo.univ.t.G) (whiskerRight_snd _ _) F₀ G →
      ∀ σ s, SecTieF C.I P F xF k σ G → P.U.toUnifPre.ExpandsG F k σ s → NuGe P.D Q F v k s 0 := by
    induction hR with
    | base => exact ⟨le_rfl, GlobalTheory.T.generator_section_expansion_nu_nonneg E H Dw l Xo c T io y C.I P hP ϖ hϖ Q hQ F v hv xF h hh⟩
    | pull k N k' a F₁ F₂ _ hk hN ha hk' hp ih =>
      refine ⟨hk' ▸ Nat.mul_pos ih.1 hN.pos, fun G hG => ?_⟩
      obtain ⟨G₁, hG₁⟩ := exists_isPullSec Xo.univ.t.G Xo.univ.t.PP.L (k : ℤ) (h ▷ Xo.univ.t.G) (whiskerRight_snd _ _) F₁
      exact GlobalTheory.T.normalised_pullback_section_nu_nonneg E H Dw l Xo c T io y C.I P hP ϖ hϖ Q hQ F v hv xF h hh k N k' a G₁ G hk hN.pos ha hk'
        (isNormPull_baseChange _ h _ _ _ hp hG₁ hG) (ih.2 G₁ hG₁)
    | move k b F₁ F₂ _ hm ih =>
      refine ⟨ih.1, fun G hG => ?_⟩
      obtain ⟨G₁, hG₁⟩ := exists_isPullSec Xo.univ.t.G Xo.univ.t.PP.L (k : ℤ) (h ▷ Xo.univ.t.G) (whiskerRight_snd _ _) F₁
      exact GlobalTheory.T.symmetric_torsion_translate_section_nu_nonneg E H Dw l Xo c T io y C.I P hP ϖ hϖ Q hQ F v hv xF h hh k (h ≫ b) G₁ G ih.1
        (isSymAct_baseChange _ h _ b hm hG₁ hG) (ih.2 G₁ hG₁)
  obtain ⟨G, hG⟩ := exists_isPullSec Xo.univ.t.G Xo.univ.t.PP.L (k : ℤ) (h ▷ Xo.univ.t.G) (whiskerRight_snd _ _) F₀
  exact GlobalTheory.T.section_regular_on_model_of_nu_nonneg E H Dw l Xo c T io y C.I P hP ϖ hϖ Q hQ F v hv xF h hh k F₀ G main.1 hG (main.2 G hG)
end GlobalTheory.ReachRegular
end
end
section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.PtTie
open ReciprocityTheory.ChartRestriction.G.TB (dAct dLin)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.PlaceInt
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.reachedSection_regular_on_integralModel : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) [StarRing (𝓞 E)], (∀ a : 𝓞 E, star a = H.bar a) → ∀ (T : CDVR) (io : c.F →+* T.Fr) (y : IntFr Xo c T io) (C : IntegralChartA3 Xo c T io y), Good3 C → ∀ (k : ℕ) (F : SecN Xo (xOf y) k), Reach Xo (sOf1 y) k F → Regular C k F := by
  first | exact @GlobalTheory.ReachRegular.regular_of_reach | exact GlobalTheory.ReachRegular.regular_of_reach | (intros; apply GlobalTheory.ReachRegular.regular_of_reach <;> assumption)
end
section
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.PtTie
open ReciprocityTheory.ChartRestriction.G.TB (dAct dLin)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.PlaceInt
namespace GlobalTheory.PlaceInt.TermBound
theorem term_bound : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) [StarRing (𝓞 E)], (∀ a : 𝓞 E, star a = H.bar a) → ∀ (T : CDVR) (io : c.F →+* T.Fr) (y : IntFr Xo c T io) (C : IntegralChartA3 Xo c T io y), Good3 C → ∀ nab : NabV Xo c, IsNab Xo c nab → ∀ (e : ℕ) (ρ : ℝ) (w : (E →+* ℂ) × ℕ → ℕ) (n : ℕ), 0 < e → ChBound C e ρ w n → ∀ (N n' A Bn : ℕ) (α β : 𝓞 E), Odd N → (N : 𝓞 E) = β * α * n' → α * H.bar α = (A : 𝓞 E) → β * H.bar β = (Bn : 𝓞 E) → IsUnit (n' : T.V) → ∀ (x₁ x₂ : Fin n → (ptO Xo (xOf y) ⟶ Xo.univ.t.G)) (F : Fin n → LB.Sec (LPow Xo.univ.t.G Xo.univ.t.PP.L ((N : ℤ) ^ 2) (ptO Xo (xOf y)))), (∀ b, x₁ b ^ (N ^ 2) = 1 ∧ x₂ b ^ (N ^ 2) = 1 ∧ (x₁ b ≫ Xo.univ.t.act.act (α * β)) ^ (n' ^ 2) = 1 ∧ (x₂ b ≫ Xo.univ.t.act.act β) ^ (n' ^ 2 * A) = 1 ∧ IsUUOver Xo.univ.t.G Xo.univ.t.PP N (sOf1 y) (x₁ b) (x₂ b) (F b)) → ∀ P : MvPolynomial (LtN Dw n) c.F, P ∈ HH c w n → MvPolynomial.map io P ∈ FFV (Dw := Dw) T w n → letI := io.toAlgebra; ((-ρ : ℝ) : EReal) ≤ nval T.V e (io (nrm Dw c w α * ((N : c.F) ^ P.totalDegree)⁻¹) * hv Xo c nab y.1 (N ^ 2) (fun b => sqN Xo N (F b)) P) := by
  intro E _ _ _ H Dw l Xo c _ hstar T io y C hC nab hnab e ρ w n he hCB N n' A Bn α β hN hNe hA hBn hn' x₁ x₂ F hx P hP hPF
  letI : Algebra c.F T.Fr := io.toAlgebra
  have hbN : H.bar (N : 𝓞 E) = N := by rw [← hstar, star_natCast]
  have hbar : H.bar (N : 𝓞 E) = H.bar β * H.bar α * n' := by
    rw [← hstar, hNe, star_mul', star_mul', star_natCast, hstar, hstar]
  have hN2' : (N : 𝓞 E) ^ 2 = (n' : 𝓞 E) ^ 2 * A * Bn := by
    linear_combination (-(N : 𝓞 E)) * hbN + H.bar (N : 𝓞 E) * hNe + (β * α * n') * hbar +
      ((n' : 𝓞 E) ^ 2 * β * H.bar β) * hA + ((n' : 𝓞 E) ^ 2 * A) * hBn
  have hN2 : N ^ 2 = n' ^ 2 * A * Bn := by exact_mod_cast hN2'
  have h45 := fun b => GlobalTheory.T.mixed_translate_pullback_eq_reached_section E H Dw l Xo T.Fr (xOf y) N n' A Bn α β hN hNe hA hBn (sOf1 y)
    (x₁ b) (x₂ b) (F b) (hx b).1 (hx b).2.1 (hx b).2.2.1 (hx b).2.2.2.1 (hx b).2.2.2.2
  choose hh hReach hPull using fun b => (h45 b).2
  have hReg := fun b => GlobalTheory.T.reachedSection_regular_on_integralModel E H Dw l Xo c hstar T io y C hC (n' ^ 2 * A) (hh b) (hReach b)
  choose f hf using fun b =>
    (GlobalTheory.T.regular_section_integral_germ_unique_scale E H Dw l Xo c hstar T io y C hC.1 (n' ^ 2 * A) (hh b)).1 (hReg b)
  obtain ⟨B, hB, h49⟩ := GlobalTheory.T.integralChart_formalBiextension_gauge_bound E H Dw l Xo c hstar T io y C
  have h48 := GlobalTheory.T.harmonicValue_integralPoint_eq_value_on_biextensionCopies E H Dw l Xo c hstar T io y C nab hnab B hB (n' ^ 2 * A) n hh f hf w P hP
  have h58 := GlobalTheory.T.harmonic_value_chain_rule_normalized_pullback E H Dw l Xo c hstar nab hnab T.Fr y.1 β Bn (n' ^ 2 * A) (N ^ 2) hBn hN2 n hh
    (fun b => sqN Xo N (F b)) hPull w P hP
  by_cases hP0 : P = 0
  · subst hP0
    have h0 : hv Xo c nab y.1 (N ^ 2) (fun b => sqN Xo N (F b)) (0 : MvPolynomial (LtN Dw n) c.F) = 0 := by
      simp [hv]
    rw [h0, mul_zero]
    unfold nval
    simp
  · have hRow : RowDeg Dw.mult n c.F (fun τ i => w (τ, i)) P := by
      unfold HH HHa at hP
      exact hP.2.2
    have hdeg := totalDegree_of_rowDeg Dw.mult n c.F (fun τ i => w (τ, i)) P hRow hP0
    beta_reduce at hdeg
    have hNn := nrm_natCast' Dw c w N
    rw [hNe, nrm_mul', nrm_mul', nrm_natCast', ← hdeg] at hNn
    have hc : nrm Dw c w α * ((N : c.F) ^ P.totalDegree)⁻¹ * nrm Dw c w β =
        ((n' : c.F) ^ P.totalDegree)⁻¹ := by
      have hN0 : ((N : c.F) ^ P.totalDegree) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hN.pos.ne')
      rw [← hNn] at hN0 ⊢
      have ha : nrm Dw c w α ≠ 0 := fun h => hN0 (by simp [h])
      have hb : nrm Dw c w β ≠ 0 := fun h => hN0 (by simp [h])
      have hn : ((n' : c.F) ^ P.totalDegree) ≠ 0 := fun h => hN0 (by simp [h])
      field_simp
    have hval : io (nrm Dw c w α * ((N : c.F) ^ P.totalDegree)⁻¹) *
        hv Xo c nab y.1 (N ^ 2) (fun b => sqN Xo N (F b)) P =
        ((n' : T.Fr) ^ P.totalDegree)⁻¹ * hv Xo c nab y.1 (n' ^ 2 * A) hh P := by
      rw [h58, RingHom.algebraMap_toAlgebra, ← _root_.mul_assoc, ← map_mul, hc, map_inv₀, map_pow, map_natCast]
    rw [hval, nval_inv_pow_mul T e n' P.totalDegree hn', h48]
    exact (h49 B hB).2.2.2 e ρ w n hCB (n' ^ 2 * A) (MvPolynomial.map io P) hPF _
end GlobalTheory.PlaceInt.TermBound
end
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.PtTie
open ReciprocityTheory.ChartRestriction.G.TB (dAct dLin)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.PlaceInt
set_option maxHeartbeats 1000000
theorem solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) [StarRing (𝓞 E)], (∀ a : 𝓞 E, star a = H.bar a) → ∀ (T : CDVR) (io : c.F →+* T.Fr) (y : IntFr Xo c T io) (C : IntegralChartA3 Xo c T io y), Good3 C → ∀ nab : NabV Xo c, IsNab Xo c nab → ∀ (e : ℕ) (ρ : ℝ) (w : (E →+* ℂ) × ℕ → ℕ) (n : ℕ), 0 < e → ChBound C e ρ w n → ∀ (N n' A Bn : ℕ) (α β : 𝓞 E), Odd N → (N : 𝓞 E) = β * α * n' → α * H.bar α = (A : 𝓞 E) → β * H.bar β = (Bn : 𝓞 E) → IsUnit (n' : T.V) → ∀ (x₁ x₂ : Fin n → (ptO Xo (xOf y) ⟶ Xo.univ.t.G)) (F : Fin n → LB.Sec (LPow Xo.univ.t.G Xo.univ.t.PP.L ((N : ℤ) ^ 2) (ptO Xo (xOf y)))), (∀ b, x₁ b ^ (N ^ 2) = 1 ∧ x₂ b ^ (N ^ 2) = 1 ∧ (x₁ b ≫ Xo.univ.t.act.act (α * β)) ^ (n' ^ 2) = 1 ∧ (x₂ b ≫ Xo.univ.t.act.act β) ^ (n' ^ 2 * A) = 1 ∧ IsUUOver Xo.univ.t.G Xo.univ.t.PP N (sOf1 y) (x₁ b) (x₂ b) (F b)) → ∀ P : MvPolynomial (LtN Dw n) c.F, P ∈ HH c w n → MvPolynomial.map io P ∈ FFV (Dw := Dw) T w n → letI := io.toAlgebra; ((-ρ : ℝ) : EReal) ≤ nval T.V e (io (nrm Dw c w α * ((N : c.F) ^ P.totalDegree)⁻¹) * hv Xo c nab y.1 (N ^ 2) (fun b => sqN Xo N (F b)) P) := by
  first | exact @GlobalTheory.PlaceInt.TermBound.term_bound | exact GlobalTheory.PlaceInt.TermBound.term_bound | (intros; apply GlobalTheory.PlaceInt.TermBound.term_bound <;> assumption)
