-- Prove2me | solution 1 for GlobalTheory.T.sum_harmonicValues_formalKernel_similitude
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T18:25:19.856763+00:00
-- url     : https://prove2.me/submissions/bfeeae9a-ed31-4a4a-9da8-e1c7ff6d6a44

import Mathlib
import Definitions.hex_24.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_SumHarmonicValuesFormalKernelSimilitude
import Definitions.hex_4f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_PlaceAdaptation_AdaptStd
import Definitions.hex_17.hex_61.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_SumHarmonicValuesFormalKernelSimilitudeStatement
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_ac.hex_23.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_UniversalCharts_LePreimageOfNil
import Theorems.hex_0e.hex_7e.Thm_Formalism_L2_Pj_isChart_iff
import Theorems.hex_c4.hex_bc.Thm_Formalism_L2_Pj_isGerm_iff
import Theorems.hex_6b.hex_3c.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdPh_cc_psIn
import Theorems.hex_d7.hex_0b.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_GermD_homAt_comp
import Theorems.hex_32.hex_5c.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_GermD_homAt_id
import Theorems.hex_8d.hex_d2.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_GermD_jet_hom_ext
import Theorems.hex_49.hex_ed.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_germSt_holds
import Theorems.hex_40.hex_88.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_finite_quotient
import Theorems.hex_14.hex_0a.Thm_GlobalTheory_FormalIsogeny_finiteReduction_iff
import Theorems.hex_41.hex_81.Thm_GlobalTheory_FormalLog_evHom_apply
import Theorems.hex_f4.hex_65.Thm_GlobalTheory_FrameBiextId_PP_op
import Theorems.hex_a9.hex_a6.Thm_GlobalTheory_FrameBiextId_VV_mul
import Theorems.hex_0e.hex_d2.Thm_GlobalTheory_FrameBiextId_formalSeriesValueAtThreePoints_eq_ev
import Theorems.hex_87.hex_14.Thm_GlobalTheory_FrameBiextId_frame_biext_dictionary_first_partial_law
import Theorems.hex_17.hex_16.Thm_GlobalTheory_FrameBiextId_frame_biext_dictionary_second_partial_law
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_c4.hex_97.Thm_GlobalTheory_FrameBiextId_hX
import Theorems.hex_88.hex_ab.Thm_GlobalTheory_FrameBiextId_jQ_X
import Theorems.hex_1e.hex_28.Thm_GlobalTheory_FrameBiextId_jQ_psJet
import Theorems.hex_30.hex_26.Thm_GlobalTheory_FrameBiextId_psJet_X
import Theorems.hex_10.hex_31.Thm_GlobalTheory_FrameBiextId_sq_ac
import Theorems.hex_74.hex_b4.Thm_GlobalTheory_FrameBiextId_sq_gen
import Theorems.hex_40.hex_15.Thm_GlobalTheory_FrameBiextId_val_peG
import Theorems.hex_77.hex_55.Thm_GlobalTheory_JacVal_jacM_eq_prod
import Theorems.hex_f2.hex_73.Thm_GlobalTheory_JetSer_jetAlg
import Theorems.hex_a1.hex_4f.Thm_GlobalTheory_JetSer_top_le_preimage_comp
import Theorems.hex_d5.hex_b4.Thm_GlobalTheory_LinkEps_linkEps
import Theorems.hex_86.hex_88.Thm_GlobalTheory_LinkLaw_linkLaw
import Theorems.hex_1f.hex_3a.Thm_GlobalTheory_LinkRel_VV_ext_pref
import Theorems.hex_81.hex_d8.Thm_GlobalTheory_LinkRel_ee_eps
import Theorems.hex_cc.hex_99.Thm_GlobalTheory_LinkRel_exists_pref
import Theorems.hex_65.hex_2f.Thm_GlobalTheory_LinkRel_mem_frame
import Theorems.hex_e7.hex_4b.Thm_GlobalTheory_ModelSquareFunctions_surjective_appTop_square
import Theorems.hex_51.hex_4a.Thm_GlobalTheory_PlaceFinHt_finHt_of_good
import Theorems.hex_27.hex_aa.Thm_GlobalTheory_PlaceFinHt_oact_natCast
import Theorems.hex_43.hex_d4.Thm_GlobalTheory_PlaceFormPt_formPt_spec
import Theorems.hex_00.hex_7c.Thm_GlobalTheory_PlaceInt_FormSum_box_shift
import Theorems.hex_1a.hex_a4.Thm_GlobalTheory_PlaceInt_FormSum_box_smul
import Theorems.hex_69.hex_e0.Thm_GlobalTheory_PlaceInt_FormSum_kerM_subset
import Theorems.hex_d9.hex_65.Thm_GlobalTheory_PlaceInt_FormSum_map_pushL
import Theorems.hex_f3.hex_9d.Thm_GlobalTheory_PlaceInt_FormSum_sim_two_sided
import Theorems.hex_72.hex_df.Thm_GlobalTheory_PlaceInt_FormSum_sum_twisted
import Theorems.hex_24.hex_ae.Thm_GlobalTheory_PlaceInt_MatAct_matV_laws
import Theorems.hex_b3.hex_d9.Thm_GlobalTheory_PlaceInt_evC_eq_algHom
import Theorems.hex_5e.hex_64.Thm_GlobalTheory_PlaceInt_evC_spec
import Theorems.hex_f9.hex_b2.Thm_GlobalTheory_PlaceInt_exists_algHom_evC
import Theorems.hex_ad.hex_2b.Thm_GlobalTheory_PlaceInt_frameTie_holds
import Theorems.hex_f2.hex_ea.Thm_GlobalTheory_PlaceInt_integralBiext_gauge_eig_bound
import Theorems.hex_83.hex_3b.Thm_GlobalTheory_PowGerm_NabJet_constantCoeff_DpolyN_eq
import Theorems.hex_7f.hex_69.Thm_GlobalTheory_PowGerm_NabJet_isLinearMap_DmonN
import Theorems.hex_53.hex_ff.Thm_GlobalTheory_PowGerm_starSt
import Theorems.hex_fe.hex_23.Thm_GlobalTheory_PowGerm_univConv
import Theorems.hex_07.hex_37.Thm_GlobalTheory_PowGerm_univSt_holds
import Theorems.hex_62.hex_bd.Thm_GlobalTheory_PtTie_IsSymAct_pow_eq_one
import Theorems.hex_58.hex_bd.Thm_GlobalTheory_RegularGerm_exists_sec_id
import Theorems.hex_77.hex_b7.Thm_GlobalTheory_RegularGerm_germIs_unique
import Theorems.hex_18.hex_c2.Thm_GlobalTheory_RegularGerm_isGerm_of_sv
import Theorems.hex_e7.hex_aa.Thm_GlobalTheory_RegularGerm_jetPt_fst
import Theorems.hex_7d.hex_60.Thm_GlobalTheory_RegularGerm_jetPt_snd
import Theorems.hex_15.hex_59.Thm_GlobalTheory_RegularGerm_psJet_map
import Theorems.hex_98.hex_fb.Thm_GlobalTheory_RegularGerm_sv_of_isGerm
import Theorems.hex_9b.hex_48.Thm_GlobalTheory_RegularGerm_tie_alg
import Theorems.hex_b1.hex_2b.Thm_GlobalTheory_SplitKernel_descends_of_allRat
import Theorems.hex_21.hex_24.Thm_GlobalTheory_SplitKernel_exists_jet_pt
import Theorems.hex_f4.hex_38.Thm_GlobalTheory_SplitKernel_isUnit_natCast_of_coprime
import Theorems.hex_ba.hex_51.Thm_GlobalTheory_SplitKernel_le_preimage_of_local
import Theorems.hex_de.hex_1a.Thm_GlobalTheory_SplitKernel_span_X_le_span_act
import Theorems.hex_98.hex_ff.Thm_GlobalTheory_SplitKernel_subA_X
import Theorems.hex_a5.hex_7c.Thm_GlobalTheory_SplitKernel_subA_apply
import Theorems.hex_f3.hex_40.Thm_GlobalTheory_SplitKernel_sub_mem_of_toJet_eq
import Theorems.hex_55.hex_9a.Thm_GlobalTheory_SymMove_act_unique
import Theorems.hex_d5.hex_12.Thm_GlobalTheory_T_connectionValueLevel_kappa_mul_pullback
import Theorems.hex_43.hex_fd.Thm_GlobalTheory_T_constantSection_eq_limitChart_point
import Theorems.hex_5c.hex_59.Thm_GlobalTheory_T_eval_iotaSeries_eq_quadratic_inversion_partials
import Theorems.hex_37.hex_28.Thm_GlobalTheory_T_eval_thetaSeries_mul_quadratic_partials
import Theorems.hex_42.hex_0d.Thm_GlobalTheory_T_exists_integral_exponential_similitude_gauge
import Theorems.hex_48.hex_a5.Thm_GlobalTheory_T_exists_powerSeries_limit_of_compatible_jetPoints
import Theorems.hex_45.hex_f5.Thm_GlobalTheory_T_exists_symmetric_lift_odd_order_localRing
import Theorems.hex_60.hex_21.Thm_GlobalTheory_T_finiteHeight_formalGroup_uniformisedModel
import Theorems.hex_30.hex_fe.Thm_GlobalTheory_T_formal_group_points_of_integral_chart_spec
import Theorems.hex_0a.hex_ac.Thm_GlobalTheory_T_gauge_thirdDifference_symmetry_integral_exponentials
import Theorems.hex_26.hex_82.Thm_GlobalTheory_T_harmonicValue_integralPoint_eq_value_on_biextensionCopies
import Theorems.hex_15.hex_99.Thm_GlobalTheory_T_integralChart_formalBiextension_gauge_bound
import Theorems.hex_51.hex_c3.Thm_GlobalTheory_T_jacobian_nonzero_splitting_of_product
import Theorems.hex_33.hex_d4.Thm_GlobalTheory_T_kills_formalPoints_iff_mem_coordinateKernel
import Theorems.hex_51.hex_f6.Thm_GlobalTheory_T_prod_symmetricTranslationUnits_eq_kappa_ratio
import Theorems.hex_a4.hex_bf.Thm_GlobalTheory_T_regular_section_integral_germ_unique_scale
import Theorems.hex_c7.hex_20.Thm_GlobalTheory_T_spec_powerSeries_hom_ext_of_jets
import Theorems.hex_31.hex_2d.Thm_GlobalTheory_T_symmetricLift_order_symmetry_multiplicativity
import Theorems.hex_f4.hex_29.Thm_GlobalTheory_ThetaPtMove_exists_secRel
import Theorems.hex_42.hex_57.Thm_GlobalTheory_ThetaPtMove_over_one
import Theorems.hex_8f.hex_c1.Thm_GlobalTheory_ThetaPtMove_over_pow
import Theorems.hex_b5.hex_45.Thm_GlobalTheory_ThetaPtMove_psi_ext
import Theorems.hex_d9.hex_b7.Thm_GlobalTheory_ThetaPtMove_symLift_move
import Theorems.hex_a6.hex_78.Thm_GlobalTheory_TransUnit_LiftLaws_pull
import Theorems.hex_7f.hex_36.Thm_GlobalTheory_TransUnit_Sm_sub_act
import Theorems.hex_d1.hex_9d.Thm_GlobalTheory_TransUnit_Sm_sub_const
import Theorems.hex_68.hex_e4.Thm_GlobalTheory_TransUnit_Sm_sub_gen
import Theorems.hex_44.hex_da.Thm_GlobalTheory_TransUnit_VV_eq
import Theorems.hex_ed.hex_f5.Thm_GlobalTheory_TransUnit_base_ext
import Theorems.hex_93.hex_d1.Thm_GlobalTheory_TransUnit_besselUnipotentSubgroup_zero_subsingleton
import Theorems.hex_a6.hex_e1.Thm_GlobalTheory_TransUnit_cstH_eq
import Theorems.hex_fa.hex_f7.Thm_GlobalTheory_TransUnit_cstH_ext
import Theorems.hex_97.hex_f6.Thm_GlobalTheory_TransUnit_evA_eq_ev
import Theorems.hex_a6.hex_5a.Thm_GlobalTheory_TransUnit_evA_gen
import Theorems.hex_6f.hex_26.Thm_GlobalTheory_TransUnit_evU_val
import Theorems.hex_ec.hex_ce.Thm_GlobalTheory_TransUnit_exists_read_gen
import Theorems.hex_42.hex_92.Thm_GlobalTheory_TransUnit_gs_read
import Theorems.hex_8c.hex_ef.Thm_GlobalTheory_TransUnit_homAt_id_comp
import Theorems.hex_b4.hex_3d.Thm_GlobalTheory_TransUnit_lift_base
import Theorems.hex_1d.hex_00.Thm_GlobalTheory_TransUnit_psum_mem
import Theorems.hex_78.hex_a5.Thm_GlobalTheory_TransUnit_ptOf_act
import Theorems.hex_0e.hex_dd.Thm_GlobalTheory_TransUnit_ptOf_gen
import Theorems.hex_40.hex_7e.Thm_GlobalTheory_TransUnit_ptOf_sub
import Theorems.hex_ee.hex_5f.Thm_GlobalTheory_TransUnit_range_mem
import Theorems.hex_e3.hex_81.Thm_GlobalTheory_TransUnit_read_lift
import Theorems.hex_36.hex_5f.Thm_GlobalTheory_TransUnit_smallPointsSubstitutionAlgHom_single_point
import Theorems.hex_cb.hex_b1.Thm_GlobalTheory_TransUnit_smallPointsSubstitutionAlgHom_three_points
import Theorems.hex_37.hex_aa.Thm_GlobalTheory_TransUnit_toSm_ac
import Theorems.hex_6f.hex_55.Thm_GlobalTheory_TransUnit_top_le_wchart
import Theorems.hex_71.hex_43.Thm_GlobalTheory_TransUnit_trU_laws
import Theorems.hex_94.hex_32.Thm_GlobalTheory_TransUnit_unitSeriesValueThreePoints_smallPoints
import Theorems.hex_75.hex_b5.Thm_GlobalTheory_TransUnit_unitSeriesValueThreePoints_substitution
import Theorems.hex_03.hex_43.Thm_GlobalTheory_TransUnit_unitSeriesValueTwoPoints_substitution
import Theorems.hex_1b.hex_94.Thm_GlobalTheory_TransUnit_unit_ext_jets
import Theorems.hex_aa.hex_17.Thm_GlobalTheory_TransUnit_unit_ext_pref
import Theorems.hex_a5.hex_74.Thm_GlobalTheory_algHom_sub_constantCoeff_mem
import Theorems.hex_ba.hex_56.Thm_GlobalTheory_existsUnique_isTwistPull
import Theorems.hex_9e.hex_8e.Thm_GlobalTheory_firstFiveLaws
import Theorems.hex_b5.hex_91.Thm_GlobalTheory_isAbelianScheme_of_pullback_univ
import Theorems.hex_74.hex_f6.Thm_GlobalTheory_span_X_pow_le_sup_of_residue
import Theorems.hex_ae.hex_24.Thm_P2M_GlobalTheory_RegularGerm_gs_spMap_to__55b452829e56
import Theorems.hex_70.hex_7e.Thm_P2M_GlobalTheory_ThetaPtMove_psi_fst__593f73f6caa4
import Theorems.hex_2c.hex_b3.Thm_P2M_GlobalTheory_ThetaPtMove_psi_snd__014c8d7c58c3
import Theorems.hex_8e.hex_ae.Thm_P2M_GlobalTheory_TransUnit_range_mem__62e81730721b
import Theorems.hex_0d.hex_27.Thm_P2M_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_face__8d4277abb339
import Theorems.hex_b0.hex_d4.Thm_P2M_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_gp_zero__bb72846b09b6
import Theorems.hex_0a.hex_7e.Thm_ReciprocityTheory_ChartRestriction_G_Chart_exists_chart
import Theorems.hex_2f.hex_4f.Thm_ReciprocityTheory_ChartRestriction_G_Chart_exists_pt
import Theorems.hex_ea.hex_40.Thm_ReciprocityTheory_ChartRestriction_G_Chart_ker_jetAug_pow
import Theorems.hex_33.hex_e3.Thm_ReciprocityTheory_ChartRestriction_G_Chart_pt_eps
import Theorems.hex_1c.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_Chart_pt_injective
import Theorems.hex_59.hex_7b.Thm_ReciprocityTheory_ChartRestriction_G_Chart_pt_left
import Theorems.hex_90.hex_17.Thm_ReciprocityTheory_ChartRestriction_G_Chart_spMap_comp
import Theorems.hex_68.hex_1c.Thm_ReciprocityTheory_ChartRestriction_G_Chart_spMap_jetAug_alt
import Theorems.hex_d3.hex_a8.Thm_ReciprocityTheory_ChartRestriction_G_Chart_spMap_left
import Theorems.hex_27.hex_6a.Thm_ReciprocityTheory_ChartRestriction_G_Chart_spMap_pt
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_13.hex_5a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_good
import Theorems.hex_0f.hex_3c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isCub_cubV
import Theorems.hex_2a.hex_eb.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_lift_transl
import Theorems.hex_7c.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_sval_of
import Theorems.hex_d1.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_twist_val
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull
import Theorems.hex_28.hex_14.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_gp_pt
import Theorems.hex_c4.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_gt_comp1_pt_right
import Theorems.hex_8e.hex_81.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_gt_const_ev_eq
import Theorems.hex_4c.hex_72.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_triple_points_zero_constant
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.PtTie
open ReciprocityTheory.ChartRestriction.G.TB (dAct dLin)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.PlaceInt
open GlobalTheory.TransUnit
namespace GlobalTheory.TransportGerm
open GlobalTheory.RegularGerm
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l} [StarRing (𝓞 E)] {T : CDVR} {io : c.F →+* T.Fr} {y : IntFr Xo c T io}
omit [StarRing (𝓞 E)]
end GlobalTheory.TransportGerm
end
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
open GlobalTheory.TransUnit
namespace GlobalTheory.TransportGerm
open GlobalTheory.RegularGerm
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l} [StarRing (𝓞 E)] {T : CDVR} {io : c.F →+* T.Fr} {y : IntFr Xo c T io}
end GlobalTheory.TransportGerm
end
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
open GlobalTheory.TransUnit
namespace GlobalTheory.TransportGerm
open GlobalTheory.RegularGerm
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l} [StarRing (𝓞 E)] {T : CDVR} {io : c.F →+* T.Fr} {y : IntFr Xo c T io}
set_option maxHeartbeats 800000
theorem exists_rel (C : IntegralChartA3 Xo c T io y) {k : ℕ} {F : SecN Xo (xOf y) k} (hF : Regular C k F) :
    ∃ s σ, RelFibre C s F ∧ RelModel C s σ := by
  letI := io.toAlgebra
  obtain ⟨σ, σt, hT1, hT2⟩ := hF
  obtain ⟨σ', hσ'⟩ := exists_sec_id C.I.G (k : ℤ) σ (baseOver (Sp T.V))
  obtain ⟨s, hs⟩ := exists_sec_id C.I.t' (k : ℤ) σt (baseOver (Sp T.Fr))
  refine ⟨s, σ', fun Z r z J J' hJ hJ' => ?_, fun Z r z J J' hJ hJ' => ?_⟩
  · have q := hT1 Z (r ≫ (snd (baseOver (Sp T.Fr)) C.I.t'.G).left)
      (r ≫ ThetaPtMove.psi (f := xOf y) C.I.m1.cart
      (T := baseOver (Sp T.Fr)) (T₀ := ptO Xo (xOf y)) (𝟙 (Sp T.Fr)) (base₁ y))
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (ThetaPtMove.psi_snd' _ _ _)).trans
        (Category.assoc _ _ _).symm))
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((ThetaPtMove.psi_fst' _ _ _).trans
        ((Over.w (fst (baseOver (Sp T.Fr)) C.I.t'.G)).trans (Over.w (snd (baseOver (Sp T.Fr)) C.I.t'.G)).symm))).trans
          (Category.assoc _ _ _).symm)) z J J' hJ hJ'
    rw [Category.comp_id, ← hs Z r z J' hJ'] at q
    rw [zpow_natCast, Units.val_pow_eq_pow_val]
    exact q
  · have q := hT2 Z (r ≫ (snd (baseOver (Sp T.Fr)) C.I.t'.G).left) z J J' hJ hJ'
    rw [Category.comp_id, ← hs Z r z J' hJ'] at q
    rw [zpow_natCast, Units.val_pow_eq_pow_val]
    refine (hσ' Z _ z J hJ).trans (Eq.trans (congrArg (fun p => sval σ p z J) ?_) q)
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (ThetaPtMove.psi_snd' _ _ _)).trans
      (Category.assoc _ _ _).symm)
end GlobalTheory.TransportGerm
end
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
open GlobalTheory.TransUnit
namespace GlobalTheory.TransportGerm
open GlobalTheory.RegularGerm
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l} [StarRing (𝓞 E)] {T : CDVR} {io : c.F →+* T.Fr} {y : IntFr Xo c T io}
set_option maxHeartbeats 1600000
theorem germIs_of_rel (hFT : ReciprocityTheory.ChartRestriction.G.PullbackSections.FrameTieSt Xo c) (C : IntegralChartA3 Xo c T io y) {k : ℕ}
    {s : LB.Sec (LPow C.I.t'.G C.I.t'.PP.L (k : ℤ) (baseOver (Sp T.Fr)))} {F : SecN Xo (xOf y) k}
    {σ : LB.Sec (LPow C.I.G.G C.I.G.PP.L (k : ℤ) (baseOver (Sp T.V)))} (h₁ : RelFibre C s F) (h₂ : RelModel C s σ)
    {g : PS T.V 1 (chD C.ch)} (hg : IsGermG C.I.G (𝟙 (Sp T.V)) (chD C.ch) C.xT C.actT C.eT C.wPT k σ g) :
    GermIs C k F g := by
  letI := io.toAlgebra
  obtain ⟨x', hx1, hx2, eL', heL'⟩ := hFT T io y C
  refine (isGerm_iff y.1 _ _ _ _ _ _ _ _).2
    (isGerm_of_sv ((isChart_iff y.1 _ _ _ _ _).1 C.ch.chart) C.ch.prim.1 C.ch.frame.gen fun m z J hJ => ?_)
  obtain ⟨J', hJ', -⟩ := exists_good C.I.t'.PP.L C.I.t'.PP.isLB z (K := PEmpty) PEmpty.elim PEmpty.elim
    (fun a => a.elim) (fun a => a.elim)
  obtain ⟨J'', hJ'', -⟩ := exists_good C.I.G.PP.L C.I.G.PP.isLB z (K := PEmpty) PEmpty.elim PEmpty.elim
    (fun a => a.elim) (fun a => a.elim)
  let ρ : Sp (Jet T.Fr (Fin 1 × Fin (chD C.ch)) m) ⟶ Sp (Jet T.V (Fin 1 × Fin (chD C.ch)) m) :=
    spMap (jetCoef (algebraMap T.V T.Fr) (Fin 1 × Fin (chD C.ch)) m)
  let i : Sp (Jet T.Fr (Fin 1 × Fin (chD C.ch)) m) ⟶ Sp (Jet T.Fr (Fin 1 × Fin (chD C.ch)) m) := 𝟙 _
  obtain ⟨f₁, f₂⟩ := heL' m _ i z J J' J'' hJ hJ' hJ''
  have a₁ := h₁ _ (i ≫ jetPt (x' m)) z J J' hJ hJ'
  have a₂ := h₂ _ (i ≫ jetPt (x' m)) z J'' J' hJ'' hJ'
  have a₃ := sv_of_isGerm hg m (i ≫ ρ) z hJ''
  have e₀ : (i ≫ jetPt (x' m)) ≫ (snd (baseOver (Sp T.Fr)) C.I.t'.G).left = i ≫ (x' m).left :=
    (Category.assoc _ _ _).trans (congrArg (i ≫ ·) (jetPt_snd (x' m)))
  have e₁ : (i ≫ jetPt (x' m)) ≫ ThetaPtMove.psi (f := xOf y) C.I.m1.cart
      (T := baseOver (Sp T.Fr)) (T₀ := ptO Xo (xOf y)) (𝟙 (Sp T.Fr)) (base₁ y) = i ≫ jetPt (C.ch.x m) := by
    refine (Category.assoc _ _ _).trans (congrArg (i ≫ ·) (ThetaPtMove.psi_ext ?_ ?_))
    · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (ThetaPtMove.psi_fst' _ _ _)).trans
        ((congrArg (_ ≫ ·) (Category.comp_id _)).trans ((jetPt_fst (x' m)).trans (jetPt_fst (C.ch.x m)).symm)))
    · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (ThetaPtMove.psi_snd' _ _ _)).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (jetPt_snd (x' m))).trans
          ((hx1 m).trans (jetPt_snd (C.ch.x m)).symm))))
  have e₂ : (i ≫ jetPt (x' m)) ≫ ThetaPtMove.psi C.I.m2.cart
      (T := baseOver (Sp T.Fr)) (T₀ := baseOver (Sp T.V)) (spMap (algebraMap T.V T.Fr)) (base₂ T) = (i ≫ ρ) ≫ jetPt (C.xT m) := by
    refine (Category.assoc _ _ _).trans ((congrArg (i ≫ ·) (ThetaPtMove.psi_ext ?_ ?_)).trans
      (Category.assoc _ _ _).symm)
    · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (ThetaPtMove.psi_fst' _ _ _)).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (jetPt_fst (x' m))).trans
          (Eq.trans ?_ ((Category.assoc _ _ _).trans (congrArg (ρ ≫ ·) (jetPt_fst (C.xT m)))).symm))))
      have q := congrArg (· ≫ C.I.G.G.hom) (hx2 m)
      have q₁ : (x' m).left ≫ C.I.t'.G.hom = spMap (algebraMap T.Fr (Jet T.Fr (Fin 1 × Fin (chD C.ch)) m)) :=
        (Over.w (x' m)).trans (Category.comp_id _)
      have q₂ : (C.xT m).left ≫ C.I.G.G.hom = spMap (algebraMap T.V (Jet T.V (Fin 1 × Fin (chD C.ch)) m)) :=
        (Over.w (C.xT m)).trans (Category.comp_id _)
      exact (congrArg (· ≫ _) q₁).symm.trans ((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) C.I.m2.cart.1.w.symm).trans ((Category.assoc _ _ _).symm.trans
          (q.trans ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) q₂))))))
    · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (ThetaPtMove.psi_snd' _ _ _)).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (jetPt_snd (x' m))).trans
          ((hx2 m).trans ((Category.assoc _ _ _).trans (congrArg (ρ ≫ ·) (jetPt_snd (C.xT m)))).symm))))
  rw [e₀, e₁, zpow_natCast, Units.val_pow_eq_pow_val] at a₁
  rw [e₀, e₂, zpow_natCast, Units.val_pow_eq_pow_val] at a₂
  rw [Category.comp_id] at f₁ f₂
  refine (tie_alg a₁ a₂ a₃ f₁ f₂).trans (congrArg₂ (· * ·) ?_ rfl)
  rw [psJet_map]
  exact gs_spMap_toΓ _ i z _
end GlobalTheory.TransportGerm
end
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
open GlobalTheory.TransUnit
namespace GlobalTheory.TransportGerm
open GlobalTheory.RegularGerm
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l} [StarRing (𝓞 E)] {T : CDVR} {io : c.F →+* T.Fr} {y : IntFr Xo c T io}
set_option maxHeartbeats 800000
theorem germIs_translate : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) [StarRing (𝓞 E)], (∀ a : 𝓞 E, star a = H.bar a) → ∀ (T : CDVR) (io : c.F →+* T.Fr) (y : IntFr Xo c T io) (C : IntegralChartA3 Xo c T io y), FrTrunc C.I.G (𝟙 (Sp T.V)) (chD C.ch) C.xT C.eT → ∀ (k : ℕ), Odd k → ∀ (a : ptO Xo (xOf y) ⟶ Xo.univ.t.G) (aV : baseOver (Sp T.V) ⟶ C.I.G.G) (r : Sp T.Fr ⟶ C.I.t'.G.left), r ≫ C.I.t'.G.hom = 𝟙 _ → r ≫ C.I.m1.φ = a.left → r ≫ C.I.m2.φ = spMap (algebraMap T.V T.Fr) ≫ aV.left → ∀ U : ThetaGrp C.I.G.G C.I.G.PP.L (k : ℤ) (baseOver (Sp T.V)), SymLift C.I.G.G C.I.G.PP.L (k : ℤ) k aV U → ∀ (F F' : SecN Xo (xOf y) k) (f f' : PS T.V 1 (chD C.ch)), Regular C k F → GermIs C k F f → Moves Xo a F F' → (∀ σ σ' : LB.Sec (LPow C.I.G.G C.I.G.PP.L (k : ℤ) (baseOver (Sp T.V))), IsGermG C.I.G (𝟙 (Sp T.V)) (chD C.ch) C.xT C.actT C.eT C.wPT k σ f → IsActOf C.I.G.G C.I.G.PP.L (k : ℤ) U σ σ' → IsGermG C.I.G (𝟙 (Sp T.V)) (chD C.ch) C.xT C.actT C.eT C.wPT k σ' f') → GermIs C k F' f' := by
  intro E _ _ _ H Dw l Xo c _ hstar T io y C hC k hk a aV r hr hr1 hr2 U hU F F' f f' hF hf hM hyp
  letI := io.toAlgebra
  have hFT := GlobalTheory.PlaceInt.frameTie_holds E H Dw l Xo c hstar
  have hA : IsAbelianScheme C.I.t'.G := isAbelianScheme_of_pullback_univ E H Dw l Xo _ C.I.t' _ C.I.m1
  obtain ⟨hak, U₀, hU₀, hact⟩ := hM
  obtain ⟨s, σ, h₁, h₂⟩ := exists_rel C hF
  obtain ⟨g, hg⟩ := germSt_holds E H (Sp T.V) C.I.G T.V (𝟙 _) (chD C.ch) C.FT C.actT
    (Fin (chD C.ch)) C.tgT (fun j => Pi.single j (1 : T.V)) C.xT C.ph1T C.ph2T C.syT C.adT C.eT C.wPT
    C.chartT C.frameT C.primT hC k σ
  obtain rfl : g = f := germIs_unique C k F _ _ (germIs_of_rel hFT C h₁ h₂ hg) hf
  obtain ⟨σ', hσ', -⟩ := existsUnique_isTwistPull _ _ _ C.I.G.PP.isLB _ (translT _ U.pt) (translPt _ U.pt)
    (lift_snd _ _) k k U.φ U.isGen σ
  let x : baseOver (Sp T.Fr) ⟶ C.I.t'.G := Over.homMk r hr
  have hx₁ : (𝟙 (Sp T.Fr) : (baseOver (Sp T.Fr)).left ⟶ (ptO Xo (xOf y)).left) ≫ a.left = x.left ≫ C.I.m1.φ :=
    (Category.id_comp _).trans hr1.symm
  have hx₂ : (spMap (algebraMap T.V T.Fr) : (baseOver (Sp T.Fr)).left ⟶ (baseOver (Sp T.V)).left) ≫ aV.left =
      x.left ≫ C.I.m2.φ := hr2.symm
  have hn : x ^ k = 1 := by
    refine Over.OverMorphism.ext (C.I.m1.cart.1.hom_ext ?_ ((Over.w _).trans (Over.w _).symm))
    have p := ThetaPtMove.over_pow (f := xOf y) C.I.m1.cart
      (T := baseOver (Sp T.Fr)) (T₀ := ptO Xo (xOf y)) (𝟙 (Sp T.Fr)) (base₁ y) hx₁ k
    rw [hak] at p
    exact p.symm.trans (ThetaPtMove.over_one (f := xOf y) C.I.m1.cart
      (T := baseOver (Sp T.Fr)) (T₀ := ptO Xo (xOf y)) (𝟙 (Sp T.Fr)) (base₁ y))
  obtain ⟨θ₁, l₁, m₁⟩ := ThetaPtMove.symLift_move (f := xOf y) C.I.m1.cart
      (T := baseOver (Sp T.Fr)) (T₀ := ptO Xo (xOf y)) (𝟙 (Sp T.Fr)) (base₁ y) C.I.rig1.1
    Xo.univ.t.PP.isLB C.I.t'.PP.isLB hx₁ hn hU₀
  obtain ⟨θ₂, l₂, m₂⟩ := ThetaPtMove.symLift_move C.I.m2.cart
      (T := baseOver (Sp T.Fr)) (T₀ := baseOver (Sp T.V)) (spMap (algebraMap T.V T.Fr)) (base₂ T) C.I.rig2.1
    C.I.G.PP.isLB C.I.t'.PP.isLB hx₂ hn hU
  obtain ⟨s₁, r₁⟩ := ThetaPtMove.exists_secRel (f := xOf y) C.I.m1.cart
      (T := baseOver (Sp T.Fr)) (T₀ := ptO Xo (xOf y)) (𝟙 (Sp T.Fr)) (base₁ y) C.I.rig1.1
    Xo.univ.t.PP.isLB C.I.t'.PP.isLB F'
  obtain ⟨s₂, r₂⟩ := ThetaPtMove.exists_secRel C.I.m2.cart
      (T := baseOver (Sp T.Fr)) (T₀ := baseOver (Sp T.V)) (spMap (algebraMap T.V T.Fr)) (base₂ T) C.I.rig2.1
    C.I.G.PP.isLB C.I.t'.PP.isLB σ'
  obtain rfl : s₁ = s₂ := SymMove.act_unique firstFiveLaws.1.globalFns hA C.I.t'.PP.isLB hk l₁ l₂
    (m₁ _ _ _ _ h₁ r₁ hact) (m₂ _ _ _ _ h₂ r₂ hσ')
  exact germIs_of_rel hFT C r₁ r₂ (hyp σ σ' hg hσ')
end GlobalTheory.TransportGerm
end
end
section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.PtTie
open ReciprocityTheory.ChartRestriction.G.TB (dAct dLin)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.PlaceInt
open GlobalTheory.TransUnit
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.germ_symmetricTranslate_fibre_eq_model : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) [StarRing (𝓞 E)], (∀ a : 𝓞 E, star a = H.bar a) → ∀ (T : CDVR) (io : c.F →+* T.Fr) (y : IntFr Xo c T io) (C : IntegralChartA3 Xo c T io y), FrTrunc C.I.G (𝟙 (Sp T.V)) (chD C.ch) C.xT C.eT → ∀ (k : ℕ), Odd k → ∀ (a : ptO Xo (xOf y) ⟶ Xo.univ.t.G) (aV : baseOver (Sp T.V) ⟶ C.I.G.G) (r : Sp T.Fr ⟶ C.I.t'.G.left), r ≫ C.I.t'.G.hom = 𝟙 _ → r ≫ C.I.m1.φ = a.left → r ≫ C.I.m2.φ = spMap (algebraMap T.V T.Fr) ≫ aV.left → ∀ U : ThetaGrp C.I.G.G C.I.G.PP.L (k : ℤ) (baseOver (Sp T.V)), SymLift C.I.G.G C.I.G.PP.L (k : ℤ) k aV U → ∀ (F F' : SecN Xo (xOf y) k) (f f' : PS T.V 1 (chD C.ch)), Regular C k F → GermIs C k F f → Moves Xo a F F' → (∀ σ σ' : LB.Sec (LPow C.I.G.G C.I.G.PP.L (k : ℤ) (baseOver (Sp T.V))), IsGermG C.I.G (𝟙 (Sp T.V)) (chD C.ch) C.xT C.actT C.eT C.wPT k σ f → IsActOf C.I.G.G C.I.G.PP.L (k : ℤ) U σ σ' → IsGermG C.I.G (𝟙 (Sp T.V)) (chD C.ch) C.xT C.actT C.eT C.wPT k σ' f') → GermIs C k F' f' := by
  first | exact @GlobalTheory.TransportGerm.germIs_translate | exact GlobalTheory.TransportGerm.germIs_translate | (intros; apply GlobalTheory.TransportGerm.germIs_translate <;> assumption)
end
section
noncomputable section
open MvPowerSeries
namespace GlobalTheory.FrameBiextId
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.FormalLog
variable {k : Type} [CommRing k] {d : ℕ}
variable {n l : ℕ}
end GlobalTheory.FrameBiextId
end
end
section
noncomputable section
open MvPowerSeries
namespace GlobalTheory.FrameBiextId
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.FormalLog
variable {k : Type} [CommRing k] {d : ℕ}
variable {n l : ℕ}
end GlobalTheory.FrameBiextId
end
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
open GlobalTheory.PlaceInt.FormalPts GlobalTheory.LinkRel GlobalTheory.FrameBiextId
namespace GlobalTheory.TransUnit
section Model
variable {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [IsAdicComplete (maximalIdeal V) V] [CharZero V]
  {d : ℕ} {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} [StarRing (𝓞 E)] {B : FB V d (𝓞 E)}
  {k n : ℕ}
end Model
end GlobalTheory.TransUnit
end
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
open GlobalTheory.PlaceInt.FormalPts GlobalTheory.LinkRel GlobalTheory.FrameBiextId
namespace GlobalTheory.TransUnit
section Model
variable {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [IsAdicComplete (maximalIdeal V) V] [CharZero V]
  {d : ℕ} {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} [StarRing (𝓞 E)] {B : FB V d (𝓞 E)}
  {k n : ℕ}
variable {t : SAB H (Sp V)} {x : ∀ m, jOG (𝟙 (Sp V)) d m 1 ⟶ t.G} {X : limO V d 1 ⟶ t.G} (hX : IsLimit x X)
variable {κ : Type} [Fintype κ] {tg : κ → (Sp (DualNumber V) ⟶ t.G.left)} {uvec : κ → Fin d → V}
  (hc : IsChartG t (𝟙 (Sp V)) d B.G.F B.A.act tg uvec x)
include hX hc
variable {j : t.PP.L.ι} (hj : ⊤ ≤ η[t.G].left ⁻¹ᵁ t.PP.L.U j)
include hj
variable {e : ∀ m, FrTyG t (𝟙 (Sp V)) d x m} {ε₀ : PS V 2 d} (hε : PowGerm.IsEps t x e j ε₀)
include hε
omit hX hc hj hε
theorem unitSeriesValueTwoPoints_smallPoints (f : (PS V 2 d)ˣ) (u v : Q V d n) : (u2 f (toSm B u) (toSm B v)).val = E2 f.val u v :=
  (congrArg (evA · f.val) (funext fun j => by fin_cases j <;> rfl)).trans (evA_toSm (B := B) ![u, v] f.val)
end Model
end GlobalTheory.TransUnit
end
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
open GlobalTheory.PlaceInt.FormalPts GlobalTheory.LinkRel GlobalTheory.FrameBiextId
namespace GlobalTheory.TransUnit
section Model
variable {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [IsAdicComplete (maximalIdeal V) V] [CharZero V]
  {d : ℕ} {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} [StarRing (𝓞 E)] {B : FB V d (𝓞 E)}
  {k n : ℕ}
variable {t : SAB H (Sp V)} {x : ∀ m, jOG (𝟙 (Sp V)) d m 1 ⟶ t.G} {X : limO V d 1 ⟶ t.G} (hX : IsLimit x X)
variable {κ : Type} [Fintype κ] {tg : κ → (Sp (DualNumber V) ⟶ t.G.left)} {uvec : κ → Fin d → V}
  (hc : IsChartG t (𝟙 (Sp V)) d B.G.F B.A.act tg uvec x)
include hX hc
variable {j : t.PP.L.ι} (hj : ⊤ ≤ η[t.G].left ⁻¹ᵁ t.PP.L.U j)
include hj
variable {e : ∀ m, FrTyG t (𝟙 (Sp V)) d x m} {ε₀ : PS V 2 d} (hε : PowGerm.IsEps t x e j ε₀)
include hε
omit hX
theorem ee_gu {ε : (PS V 2 d)ˣ} (h : ε.val = ε₀) {m : ℕ} {y : (jOG (𝟙 (Sp V)) d m n).left} {J}
    (hJ : Pref t.PP.L j y J) (u v : Q V d n) : ee x e y J u v =
      gu (A := Jet V (Fin n × Fin d) m) y (Units.map (jetA (V := V) (Fin n × Fin d) m : PS V n d →* _) (u2 ε (toSm B u) (toSm B v))) :=
  Units.ext ((ee_eps hc.zero hj hε hJ u v).symm.trans ((VV_eq m y _).trans (by rw [← h, ← unitSeriesValueTwoPoints_smallPoints (B := B)]; rfl)))
end Model
end GlobalTheory.TransUnit
end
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
open GlobalTheory.PlaceInt.FormalPts GlobalTheory.LinkRel GlobalTheory.FrameBiextId
namespace GlobalTheory.TransUnit
section Model
variable {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [IsAdicComplete (maximalIdeal V) V] [CharZero V]
  {d : ℕ} {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} [StarRing (𝓞 E)] {B : FB V d (𝓞 E)}
  {k n : ℕ}
end Model
end GlobalTheory.TransUnit
end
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
open GlobalTheory.PlaceInt.FormalPts GlobalTheory.LinkRel GlobalTheory.FrameBiextId
namespace GlobalTheory.TransUnit
section Model
variable {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [IsAdicComplete (maximalIdeal V) V] [CharZero V]
  {d : ℕ} {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} [StarRing (𝓞 E)] {B : FB V d (𝓞 E)}
  {k n : ℕ}
variable {t : SAB H (Sp V)} {x : ∀ m, jOG (𝟙 (Sp V)) d m 1 ⟶ t.G} {X : limO V d 1 ⟶ t.G} (hX : IsLimit x X)
include hX
end Model
end GlobalTheory.TransUnit
end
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
open GlobalTheory.PlaceInt.FormalPts
namespace GlobalTheory.TransUnit
section Small
variable {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [IsAdicComplete (maximalIdeal V) V] [CharZero V]
  {d : ℕ} {O : Type} [CommRing O] [StarRing O]
variable {B : FB V d O} {l m n : ℕ}
end Small
end GlobalTheory.TransUnit
end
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
open GlobalTheory.PlaceInt.FormalPts
namespace GlobalTheory.TransUnit
section Small
variable {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [IsAdicComplete (maximalIdeal V) V] [CharZero V]
  {d : ℕ} {O : Type} [CommRing O] [StarRing O]
variable {B : FB V d O} {l m n : ℕ}
end Small
end GlobalTheory.TransUnit
end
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
open GlobalTheory.PlaceInt.FormalPts
namespace GlobalTheory.TransUnit
section Small
variable {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [IsAdicComplete (maximalIdeal V) V] [CharZero V]
  {d : ℕ} {O : Type} [CommRing O] [StarRing O]
variable {B : FB V d O} {l m n : ℕ}
end Small
end GlobalTheory.TransUnit
end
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
open GlobalTheory.PlaceInt.FormalPts GlobalTheory.LinkRel GlobalTheory.FrameBiextId
namespace GlobalTheory.TransUnit
section Model
variable {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [IsAdicComplete (maximalIdeal V) V] [CharZero V]
  {d : ℕ} {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} [StarRing (𝓞 E)] {B : FB V d (𝓞 E)}
  {k n : ℕ}
end Model
end GlobalTheory.TransUnit
end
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
open GlobalTheory.PlaceInt.FormalPts GlobalTheory.LinkRel GlobalTheory.FrameBiextId
namespace GlobalTheory.TransUnit
section Model
variable {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [IsAdicComplete (maximalIdeal V) V] [CharZero V]
  {d : ℕ} {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} [StarRing (𝓞 E)] {B : FB V d (𝓞 E)}
  {k n : ℕ}
variable {t : SAB H (Sp V)} {x : ∀ m, jOG (𝟙 (Sp V)) d m 1 ⟶ t.G} {X : limO V d 1 ⟶ t.G} (hX : IsLimit x X)
variable {κ : Type} [Fintype κ] {tg : κ → (Sp (DualNumber V) ⟶ t.G.left)} {uvec : κ → Fin d → V}
  (hc : IsChartG t (𝟙 (Sp V)) d B.G.F B.A.act tg uvec x)
include hX hc
variable {j : t.PP.L.ι} (hj : ⊤ ≤ η[t.G].left ⁻¹ᵁ t.PP.L.U j)
include hj
variable {e : ∀ m, FrTyG t (𝟙 (Sp V)) d x m} {ε₀ : PS V 2 d} (hε : PowGerm.IsEps t x e j ε₀)
include hε
theorem cub_diff (hf : IsFrameG t (𝟙 (Sp V)) d x B.G.F B.A.act B.ph1 B.ph2 B.sy B.ad e) {ε : (PS V 2 d)ˣ}
    (h : ε.val = ε₀) {θ p₁ p₂ : (PS V 3 d)ˣ} (h₁ : p₁.val = B.ph1) (h₂ : p₂.val = B.ph2)
    (hθ : ∀ (n : ℕ) (A : Type) [CommRing A] [Algebra V A]
      (ψ : PS V n d →ₐ[V] A) (z : Sp A) (J), Pref t.PP.L j z J → ∀ a b c : Sm B n,
      cubV t.cub (T := overAt (𝟙 (Sp V)) A) z J (Formalism.L2.Pj.homAt (𝟙 (Sp V)) ψ ≫ ptOf X a)
        (Formalism.L2.Pj.homAt (𝟙 (Sp V)) ψ ≫ ptOf X b) (Formalism.L2.Pj.homAt (𝟙 (Sp V)) ψ ≫ ptOf X c) =
        gu z (Units.map (ψ : PS V n d →* A) (u3 θ a b c))) (a b c : Sm B n) :
    u3 θ a b c = u3 p₁ a b c * (u2 ε (a * b) c / (u2 ε a c * u2 ε b c)) ∧
    u3 θ a b c = u3 p₂ a b c * (u2 ε a (b * c) / (u2 ε a b * u2 ε a c)) := by
  let g : Fin 3 → Sm B 3 := fun i => toSm B (gen i)
  have r : u3 θ (g 0) (g 1) (g 2) = u3 p₁ (g 0) (g 1) (g 2) * (u2 ε (g 0 * g 1) (g 2) / (u2 ε (g 0) (g 2) * u2 ε (g 1) (g 2))) ∧
      u3 θ (g 0) (g 1) (g 2) = u3 p₂ (g 0) (g 1) (g 2) * (u2 ε (g 0) (g 1 * g 2) / (u2 ε (g 0) (g 1) * u2 ε (g 0) (g 2))) := by
    refine ⟨unit_ext_jets j fun m y J hJ => ?_, unit_ext_jets j fun m y J hJ => ?_⟩
    · have q := frame_biext_dictionary_first_partial_law hJ.1 hf (gen 0 : Q V d 3) (gen 1) (gen 2)
      have c := hθ 3 _ (jetA _ m) y J hJ (g 0) (g 1) (g 2)
      simp only [g, jet_ptOf hX] at c
      rw [VV_eq, ← h₁, ← unitSeriesValueThreePoints_smallPoints (B := B), c, ee_gu hc hj hε h hJ, ee_gu hc hj hε h hJ, ee_gu hc hj hε h hJ,
        toSm_op] at q
      have q' : gu (A := Jet V (Fin 3 × Fin d) m) y (Units.map (jetA (V := V) (Fin 3 × Fin d) m : PS V 3 d →* _) (u3 p₁ (g 0) (g 1) (g 2))) = _ :=
        Units.ext q
      simp only [map_mul, map_div, q', g]
      apply Additive.ofMul.injective
      simp only [ofMul_mul, ofMul_div, ofMul_inv]
      abel
    · have q := frame_biext_dictionary_second_partial_law hJ.1 hf (gen 0 : Q V d 3) (gen 1) (gen 2)
      have c := hθ 3 _ (jetA _ m) y J hJ (g 0) (g 1) (g 2)
      simp only [g, jet_ptOf hX] at c
      rw [VV_eq, ← h₂, ← unitSeriesValueThreePoints_smallPoints (B := B), c, ee_gu hc hj hε h hJ, ee_gu hc hj hε h hJ, ee_gu hc hj hε h hJ,
        toSm_op] at q
      have q' : gu (A := Jet V (Fin 3 × Fin d) m) y (Units.map (jetA (V := V) (Fin 3 × Fin d) m : PS V 3 d →* _) (u3 p₂ (g 0) (g 1) (g 2))) = _ :=
        Units.ext q
      simp only [map_mul, map_div, q', g]
      apply Additive.ofMul.injective
      simp only [ofMul_mul, ofMul_div, ofMul_inv]
      abel
  have s : ∀ i, Sm.sub ![a, b, c] (g i) = ![a, b, c] i := Sm.sub_gen _
  have r₁ := congrArg (evU ![a, b, c]) r.1
  have r₂ := congrArg (evU ![a, b, c]) r.2
  simp only [map_mul (evU _), map_div (evU _), ← unitSeriesValueThreePoints_substitution, ← unitSeriesValueTwoPoints_substitution, map_mul (Sm.sub _), s] at r₁ r₂
  exact ⟨r₁, r₂⟩
end Model
end GlobalTheory.TransUnit
end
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
open GlobalTheory.PlaceInt.FormalPts GlobalTheory.LinkRel GlobalTheory.FrameBiextId
namespace GlobalTheory.TransUnit
section Model
variable {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [IsAdicComplete (maximalIdeal V) V] [CharZero V]
  {d : ℕ} {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} [StarRing (𝓞 E)] {B : FB V d (𝓞 E)}
  {k n : ℕ}
variable {t : SAB H (Sp V)} {x : ∀ m, jOG (𝟙 (Sp V)) d m 1 ⟶ t.G} {X : limO V d 1 ⟶ t.G} (hX : IsLimit x X)
variable {κ : Type} [Fintype κ] {tg : κ → (Sp (DualNumber V) ⟶ t.G.left)} {uvec : κ → Fin d → V}
  (hc : IsChartG t (𝟙 (Sp V)) d B.G.F B.A.act tg uvec x)
include hX hc
variable {j : t.PP.L.ι} (hj : ⊤ ≤ η[t.G].left ⁻¹ᵁ t.PP.L.U j)
include hj
variable {e : ∀ m, FrTyG t (𝟙 (Sp V)) d x m} {ε₀ : PS V 2 d} (hε : PowGerm.IsEps t x e j ε₀)
include hε
omit hX hc hj hε
theorem evA_one (f : PS V 1 d) : evA ![(1 : Sm B n)] f = MvPowerSeries.C (MvPowerSeries.constantCoeff f) := by
  rw [evA_apply]
  refine evC_eq_algHom _ (fun p => (![(1 : Sm B n)] p.1).2 p.2) ((Algebra.ofId V (PS V n d)).comp
    { (MvPowerSeries.constantCoeff : PS V 1 d →+* V) with commutes' := fun c => MvPowerSeries.constantCoeff_C c })
    (fun p => ?_) f
  obtain ⟨i, l⟩ := p
  fin_cases i
  exact (congrArg (Algebra.ofId V (PS V n d)) (MvPowerSeries.constantCoeff_X _)).trans (map_zero _)
end Model
end GlobalTheory.TransUnit
end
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
open GlobalTheory.PlaceInt.FormalPts GlobalTheory.LinkRel GlobalTheory.FrameBiextId
namespace GlobalTheory.TransUnit
section Model
variable {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [IsAdicComplete (maximalIdeal V) V] [CharZero V]
  {d : ℕ} {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} [StarRing (𝓞 E)] {B : FB V d (𝓞 E)}
  {k n : ℕ}
variable {t : SAB H (Sp V)} {x : ∀ m, jOG (𝟙 (Sp V)) d m 1 ⟶ t.G} {X : limO V d 1 ⟶ t.G} (hX : IsLimit x X)
variable {κ : Type} [Fintype κ] {tg : κ → (Sp (DualNumber V) ⟶ t.G.left)} {uvec : κ → Fin d → V}
  (hc : IsChartG t (𝟙 (Sp V)) d B.G.F B.A.act tg uvec x)
include hX hc
variable {j : t.PP.L.ι} (hj : ⊤ ≤ η[t.G].left ⁻¹ᵁ t.PP.L.U j)
include hj
variable {e : ∀ m, FrTyG t (𝟙 (Sp V)) d x m} {ε₀ : PS V 2 d} (hε : PowGerm.IsEps t x e j ε₀)
include hε
omit hX hc hj hε
theorem exists_unit_ph : (∃ p : (PS V 3 d)ˣ, p.val = B.ph1 ∧ ∀ (n : ℕ) (y z : Sm B n), u3 p 1 y z = 1) ∧
    ∃ p : (PS V 3 d)ˣ, p.val = B.ph2 ∧ ∀ (n : ℕ) (y z : Sm B n), u3 p y 1 z = 1 := by
  have un : ∀ (f : PS V 3 d) (b : Fin 3 → Pt V 2 d), (∀ i, TB.WickVanishing.GP (b i)) → ev b f = 1 → IsUnit f := fun f b hb h => by
    have := congrArg MvPowerSeries.constantCoeff h
    rw [TB.WickVanishing.gt_const_ev_eq _ hb, map_one] at this
    rw [MvPowerSeries.isUnit_iff_constantCoeff, this]
    exact isUnit_one
  have g0 := TB.WickVanishing.gp_pt (k := V) (d := d) (0 : Fin 2)
  have g1 := TB.WickVanishing.gp_pt (k := V) (d := d) (1 : Fin 2)
  refine ⟨⟨(un _ _ (TB.WickVanishing.triple_points_zero_constant TB.WickVanishing.gp_zero₂ g0 g1) B.cocycleLeft_zero_fst).unit, rfl, fun n y z => ?_⟩,
    ⟨(un _ _ (TB.WickVanishing.triple_points_zero_constant g0 TB.WickVanishing.gp_zero₂ g1) B.cocycleRight_zero_snd).unit, rfl, fun n y z => ?_⟩⟩
  · have h : u3 (un _ _ (TB.WickVanishing.triple_points_zero_constant TB.WickVanishing.gp_zero₂ g0 g1) B.cocycleLeft_zero_fst).unit (1 : Sm B 2) (Sm.gen B 0) (Sm.gen B 1) = 1 :=
      Units.ext ((unitSeriesValueThreePoints_smallPoints (B := B) _ 0 (gen 0) (gen 1)).trans ((formalSeriesValueAtThreePoints_eq_ev _ _ _ _).trans B.cocycleLeft_zero_fst))
    have := congrArg (evU ![y, z]) h
    rwa [← unitSeriesValueThreePoints_substitution, map_one, map_one, Sm.sub_gen, Sm.sub_gen] at this
  · have h : u3 (un _ _ (TB.WickVanishing.triple_points_zero_constant g0 TB.WickVanishing.gp_zero₂ g1) B.cocycleRight_zero_snd).unit (Sm.gen B 0) (1 : Sm B 2) (Sm.gen B 1) = 1 :=
      Units.ext ((unitSeriesValueThreePoints_smallPoints (B := B) _ (gen 0) 0 (gen 1)).trans ((formalSeriesValueAtThreePoints_eq_ev _ _ _ _).trans B.cocycleRight_zero_snd))
    have := congrArg (evU ![y, z]) h
    rwa [← unitSeriesValueThreePoints_substitution, map_one, map_one, Sm.sub_gen, Sm.sub_gen] at this
end Model
end GlobalTheory.TransUnit
end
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
open GlobalTheory.PlaceInt.FormalPts GlobalTheory.LinkRel GlobalTheory.FrameBiextId
namespace GlobalTheory.TransUnit
section Model
variable {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [IsAdicComplete (maximalIdeal V) V] [CharZero V]
  {d : ℕ} {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} [StarRing (𝓞 E)] {B : FB V d (𝓞 E)}
  {k n : ℕ}
variable {t : SAB H (Sp V)} {x : ∀ m, jOG (𝟙 (Sp V)) d m 1 ⟶ t.G} {X : limO V d 1 ⟶ t.G} (hX : IsLimit x X)
variable {κ : Type} [Fintype κ] {tg : κ → (Sp (DualNumber V) ⟶ t.G.left)} {uvec : κ → Fin d → V}
  (hc : IsChartG t (𝟙 (Sp V)) d B.G.F B.A.act tg uvec x)
include hX hc
variable {j : t.PP.L.ι} (hj : ⊤ ≤ η[t.G].left ⁻¹ᵁ t.PP.L.U j)
include hj
variable {e : ∀ m, FrTyG t (𝟙 (Sp V)) d x m} {ε₀ : PS V 2 d} (hε : PowGerm.IsEps t x e j ε₀)
include hε
theorem germ_read {ε : (PS V 2 d)ˣ} (h : ε.val = ε₀) {wP : PrimTyG t} {ρ : (PS V 1 d)ˣ}
    (hρ : ∀ (n : ℕ) (A : Type) [CommRing A] [Algebra V A]
      (ψ : PS V n d →ₐ[V] A) (z : Sp A) (J), Pref t.PP.L j z J → ∀ a : Sm B n,
      val wP (Formalism.L2.Pj.homAt (𝟙 (Sp V)) ψ ≫ ptOf X a).left z J = gu z (Units.map (ψ : PS V n d →* A) (u1 ρ a)))
    {k : ℕ} {s : LB.Sec (LPow t.G t.PP.L (k : ℤ) (baseOver (Sp V)))} {S f : PS V 1 d}
    (hS : ∀ (n : ℕ) (A : Type) [CommRing A] [Algebra V A]
      (ψ : PS V n d →ₐ[V] A) (z : Sp A) (J), Pref t.PP.L j z J → ∀ (a : Sm B n) (σ : overAt (𝟙 (Sp V)) A ⟶ baseOver (Sp V)),
      RegularGerm.sv t s (lift σ (Formalism.L2.Pj.homAt (𝟙 (Sp V)) ψ ≫ ptOf X a)).left z J = cstH z (ψ (evA ![a] S)))
    (hg : IsGermG t (𝟙 (Sp V)) d x B.A.act e wP k s f) :
    S = f * ((u1 ρ (Sm.gen B 0) * u2 ε (Sm.gen B 0) (Sm.act B H.w0 (Sm.gen B 0))) ^ k).val := by
  have id1 : ∀ f : PS V 1 d, evA ![(Sm.gen B 0 : Sm B 1)] f = f := fun f =>
    (congrArg (evA · f) (funext fun j => by fin_cases j; rfl)).trans (evA_gen f)
  refine VV_ext_pref j fun m y J hJ => ?_
  have q := RegularGerm.sv_of_isGerm hg m (𝟙 _) y hJ.1
  have a := hS 1 _ (jetA _ m) y J hJ (Sm.gen B 0) (jBaseG (𝟙 (Sp V)) d m 1)
  have b := hρ 1 _ (jetA _ m) y J hJ (Sm.gen B 0)
  rw [ptOf_gen, hX m] at a b
  rw [id1] at a
  have i : 𝟙 _ ≫ RegularGerm.jetPt (x m) = (lift (jBaseG (𝟙 (Sp V)) d m 1) (x m)).left := by
    rw [Category.id_comp, RegularGerm.jetPt, ← Over.comp_left, ptSecT, lift_whiskerRight, Category.id_comp]
  have i0 : (Formalism.L2.Pj.homAt (𝟙 (Sp V)) (jQ m (gen : Fin 1 → Q V d 1))).left = 𝟙 _ := by
    have : jQ m (gen : Fin 1 → Q V d 1) = AlgHom.id V _ := GermD.jet_hom_ext fun p => (jQ_X m _ p).trans (psJet_X m p)
    rw [this, GermD.homAt_id, Over.id_left]
  have c := val_peG x hJ.1 e (gen : Fin 1 → Q V d 1)
    ![fun j => MvPolynomial.X ((0 : Fin 1), j), fun j => psIn d m ![0] (B.A.act H.w0 j)] (gen 0) (ac (AQ B.A H.w0) (gen 0))
    (by rintro ⟨l, j⟩; fin_cases l; exacts [FrameBiextId.hX 0 j, hA _ 0 j])
    (by rintro ⟨l, j⟩; fin_cases l; exacts [MvPolynomial.constantCoeff_X _ _, (FBIdPh.cc_psIn d m _ _).trans (B.A.const _ j)])
  rw [i0, sq_ac, sq_gen, ee_gu hc hj hε h hJ, toSm_ac] at c
  have v : val (eLG t (𝟙 (Sp V)) d x B.A.act e wP m) (𝟙 _) y J = gu (A := Jet V (Fin 1 × Fin d) m) y
      (Units.map (jetA (V := V) (Fin 1 × Fin d) m : PS V 1 d →* _) (u1 ρ (Sm.gen B 0) * u2 ε (Sm.gen B 0) (Sm.act B H.w0 (Sm.gen B 0)))) := by
    rw [map_mul, map_mul]
    refine (val_mul hJ.1 _ _ _).trans (congrArg₂ (· * ·) ((val_pull hJ.1 _ _ _).trans ?_) c)
    rw [Category.id_comp]
    exact b
  rw [i, v, ← map_pow, ← map_pow] at q
  rw [VV_mul, VV_eq, ← a, q, VV_eq m y (Units.val _)]
  rfl
end Model
end GlobalTheory.TransUnit
end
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
open GlobalTheory.PlaceInt.FormalPts GlobalTheory.LinkRel GlobalTheory.FrameBiextId
namespace GlobalTheory.TransUnit
section Model
variable {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [IsAdicComplete (maximalIdeal V) V] [CharZero V]
  {d : ℕ} {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} [StarRing (𝓞 E)] {B : FB V d (𝓞 E)}
  {k n : ℕ}
variable {t : SAB H (Sp V)} {x : ∀ m, jOG (𝟙 (Sp V)) d m 1 ⟶ t.G} {X : limO V d 1 ⟶ t.G} (hX : IsLimit x X)
variable {κ : Type} [Fintype κ] {tg : κ → (Sp (DualNumber V) ⟶ t.G.left)} {uvec : κ → Fin d → V}
  (hc : IsChartG t (𝟙 (Sp V)) d B.G.F B.A.act tg uvec x)
include hX hc
variable {j : t.PP.L.ι} (hj : ⊤ ≤ η[t.G].left ⁻¹ᵁ t.PP.L.U j)
include hj
variable {e : ∀ m, FrTyG t (𝟙 (Sp V)) d x m} {ε₀ : PS V 2 d} (hε : PowGerm.IsEps t x e j ε₀)
include hε
omit hX
theorem isUnit_eps : IsUnit ε₀ := by
  obtain ⟨u, hu⟩ := exists_read_gen (j := j)
    (φ := cφG t ![jptG t (𝟙 (Sp V)) d x 0 (0 : Fin 2), jptG t (𝟙 (Sp V)) d x 0 (1 : Fin 2)]) (ε := cε 2) (e 0)
    (𝟙 (Sp (Jet V (Fin 2 × Fin d) 0))) (fun I y _ => Set.mem_iInter.1 (mem_frame hc.zero hj 0 y) I)
  have h : psJet 0 ε₀ = u.val := cstH_ext fun z => by
    obtain ⟨J, hJ⟩ := exists_pref t.PP.L j t.PP.isLB (Z := Sp (Jet V (Fin 2 × Fin d) 0)) z
    have a := hu _ (RingHom.id _) z J hJ
    have i : spMap (RingHom.id (Jet V (Fin 2 × Fin d) 0)) = 𝟙 _ := Spec.map_id _
    rw [i, Category.id_comp] at a
    have b := hε 0 z J hJ.1 (fun I => hJ.2 _ (Set.mem_iInter.1 (mem_frame hc.zero hj 0 z) I))
    exact (cstH_eq z _).trans (b.symm.trans (congrArg Units.val a))
  let χ : PS V 2 d →ₐ[V] V := (jetAug : Jet V _ 0 →ₐ[V] V).comp (jetA _ 0)
  have hs : Function.Surjective (χ : PS V 2 d →+* V) := fun a => ⟨algebraMap V _ a, χ.commutes a⟩
  have : IsLocalHom (χ : PS V 2 d →+* V) := IsLocalHom.of_surjective _ hs
  refine isUnit_of_map_unit (χ : PS V 2 d →+* V) _ ?_
  show IsUnit (jetAug (psJet 0 ε₀))
  rw [h]
  exact u.isUnit.map _
end Model
end GlobalTheory.TransUnit
end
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
open GlobalTheory.PlaceInt.FormalPts GlobalTheory.LinkRel GlobalTheory.FrameBiextId
namespace GlobalTheory.TransUnit
section Model
variable {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [IsAdicComplete (maximalIdeal V) V] [CharZero V]
  {d : ℕ} {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} [StarRing (𝓞 E)] {B : FB V d (𝓞 E)}
  {k n : ℕ}
variable {t : SAB H (Sp V)} {x : ∀ m, jOG (𝟙 (Sp V)) d m 1 ⟶ t.G} {X : limO V d 1 ⟶ t.G} (hX : IsLimit x X)
end Model
end GlobalTheory.TransUnit
end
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
open GlobalTheory.PlaceInt.FormalPts GlobalTheory.LinkRel GlobalTheory.FrameBiextId
namespace GlobalTheory.TransUnit
section Model
variable {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [IsAdicComplete (maximalIdeal V) V] [CharZero V]
  {d : ℕ} {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} [StarRing (𝓞 E)] {B : FB V d (𝓞 E)}
  {k n : ℕ}
variable {t : SAB H (Sp V)} {x : ∀ m, jOG (𝟙 (Sp V)) d m 1 ⟶ t.G} {X : limO V d 1 ⟶ t.G} (hX : IsLimit x X)
variable {κ : Type} [Fintype κ] {tg : κ → (Sp (DualNumber V) ⟶ t.G.left)} {uvec : κ → Fin d → V}
  (hc : IsChartG t (𝟙 (Sp V)) d B.G.F B.A.act tg uvec x)
include hX hc
end Model
end GlobalTheory.TransUnit
end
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
open GlobalTheory.PlaceInt.FormalPts GlobalTheory.LinkRel GlobalTheory.FrameBiextId
namespace GlobalTheory.TransUnit
section Model
variable {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [IsAdicComplete (maximalIdeal V) V] [CharZero V]
  {d : ℕ} {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} [StarRing (𝓞 E)] {B : FB V d (𝓞 E)}
  {k n : ℕ}
variable {t : SAB H (Sp V)} {x : ∀ m, jOG (𝟙 (Sp V)) d m 1 ⟶ t.G} {X : limO V d 1 ⟶ t.G} (hX : IsLimit x X)
variable {κ : Type} [Fintype κ] {tg : κ → (Sp (DualNumber V) ⟶ t.G.left)} {uvec : κ → Fin d → V}
  (hc : IsChartG t (𝟙 (Sp V)) d B.G.F B.A.act tg uvec x)
include hX hc
variable {j : t.PP.L.ι} (hj : ⊤ ≤ η[t.G].left ⁻¹ᵁ t.PP.L.U j)
include hj
theorem read_cub : ∃ θ : (PS V 3 d)ˣ, ∀ (n : ℕ) (A : Type) [CommRing A] [Algebra V A]
    (ψ : PS V n d →ₐ[V] A) (z : Sp A) (J), Pref t.PP.L j z J → ∀ a b c : Sm B n,
      cubV t.cub (T := overAt (𝟙 (Sp V)) A) z J (Formalism.L2.Pj.homAt (𝟙 (Sp V)) ψ ≫ ptOf X a)
        (Formalism.L2.Pj.homAt (𝟙 (Sp V)) ψ ≫ ptOf X b) (Formalism.L2.Pj.homAt (𝟙 (Sp V)) ψ ≫ ptOf X c) =
        gu z (Units.map (ψ : PS V n d →* A) (u3 θ a b c)) := by
  obtain ⟨θ, hθ⟩ := exists_read_gen (j := j) (φ := thφ t.G (x3 t.G)) (ε := thε) t.cub.t
    (lift (ptOf X (Sm.gen B (0 : Fin 3))) (lift (ptOf X (Sm.gen B 1)) (ptOf X (Sm.gen B 2)))).left (fun I => by
      refine range_mem' hX hc _ hj (psum_mem hX hc _ (x3 t.G) (fun i => ?_) I.down) (Over.comp_left _ _ _ _ _).symm
      fin_cases i
      · exact ⟨Sm.gen B 0, by simp [x3]; rfl⟩
      · exact ⟨Sm.gen B 1, by simp [x3]; rfl⟩
      · exact ⟨Sm.gen B 2, by simp [x3]; rfl⟩)
  refine ⟨θ, fun n A _ _ ψ z J hJ a b c => Eq.trans ?_ (hθ A (ψ.comp (evA ![a, b, c])) z J hJ)⟩
  have e : lift (Formalism.L2.Pj.homAt (𝟙 (Sp V)) ψ ≫ ptOf X a) (lift (Formalism.L2.Pj.homAt (𝟙 (Sp V)) ψ ≫ ptOf X b)
      (Formalism.L2.Pj.homAt (𝟙 (Sp V)) ψ ≫ ptOf X c)) = Formalism.L2.Pj.homAt (𝟙 (Sp V)) (ψ.comp (evA ![a, b, c])) ≫
      lift (ptOf X (Sm.gen B (0 : Fin 3))) (lift (ptOf X (Sm.gen B 1)) (ptOf X (Sm.gen B 2))) := by
    simp only [← GermD.homAt_comp, comp_lift, Category.assoc, ptOf_sub, Sm.sub_gen]
    rfl
  rw [cubV, e]
  rfl
end Model
end GlobalTheory.TransUnit
end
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
open GlobalTheory.PlaceInt.FormalPts GlobalTheory.LinkRel GlobalTheory.FrameBiextId
namespace GlobalTheory.TransUnit
section Model
variable {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [IsAdicComplete (maximalIdeal V) V] [CharZero V]
  {d : ℕ} {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} [StarRing (𝓞 E)] {B : FB V d (𝓞 E)}
  {k n : ℕ}
variable {t : SAB H (Sp V)} {x : ∀ m, jOG (𝟙 (Sp V)) d m 1 ⟶ t.G} {X : limO V d 1 ⟶ t.G} (hX : IsLimit x X)
variable {κ : Type} [Fintype κ] {tg : κ → (Sp (DualNumber V) ⟶ t.G.left)} {uvec : κ → Fin d → V}
  (hc : IsChartG t (𝟙 (Sp V)) d B.G.F B.A.act tg uvec x)
include hX hc
variable {j : t.PP.L.ι} (hj : ⊤ ≤ η[t.G].left ⁻¹ᵁ t.PP.L.U j)
include hj
theorem read_prim (wP : PrimTyG t) : ∃ ρ : (PS V 1 d)ˣ, ∀ (n : ℕ) (A : Type) [CommRing A] [Algebra V A]
    (ψ : PS V n d →ₐ[V] A) (z : Sp A) (J), Pref t.PP.L j z J → ∀ a : Sm B n,
      val wP (Formalism.L2.Pj.homAt (𝟙 (Sp V)) ψ ≫ ptOf X a).left z J = gu z (Units.map (ψ : PS V n d →* A) (u1 ρ a)) := by
  have g : X ∈ (ptH hX hc 1).range := ⟨Sm.gen B 0, ptOf_gen⟩
  obtain ⟨ρ, hρ⟩ := exists_read_gen (j := j) wP X.left (by
    rintro (i | I)
    · exact range_mem' hX hc _ hj g (Category.comp_id _)
    · refine range_mem' hX hc _ hj (psum_mem hX hc X ![𝟙 t.G, t.act.act H.w0] (fun i => ?_) I.down) (Over.comp_left _ _ _ _ _).symm
      fin_cases i
      · exact (congrArg (· ∈ (ptH hX hc 1).range) (Category.comp_id X)).mpr g
      · exact ⟨Sm.act B H.w0 (Sm.gen B 0), (ptOf_act hX hc _ _).trans (by rw [ptOf_gen]; rfl)⟩)
  refine ⟨ρ, fun n A _ _ ψ z J hJ a => Eq.trans ?_ (hρ A (ψ.comp (evA ![a])) z J hJ)⟩
  rw [ptOf, ← Category.assoc, GermD.homAt_comp]
  rfl
end Model
end GlobalTheory.TransUnit
end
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
open GlobalTheory.PlaceInt.FormalPts GlobalTheory.LinkRel GlobalTheory.FrameBiextId
namespace GlobalTheory.TransUnit
section Read
variable {A : Type} [CommRing A]
variable {X Y : Scheme.{0}} {L : LB X} {j : L.ι} {K : Type} [Fintype K] {φ : K → (Y ⟶ X)} {ε : K → ℤ}
theorem exists_read_sec (s : LB.Sec (LB.LinComb L φ ε)) (r : Sp A ⟶ Y) (h : ∀ k, ⊤ ≤ (r ≫ φ k) ⁻¹ᵁ L.U j) :
    ∃ u : A, ∀ (A' : Type) [CommRing A'] (ψ : A →+* A') (z : Sp A') (J), Pref L j z J →
      sval s (spMap ψ ≫ r) z J = cstH z (ψ u) := by
  have h' := top_le_wchart r h
  refine ⟨_, fun A' _ ψ z J hJ => Eq.trans ?_ (gs_read r _ h' (s.f fun _ => j) ψ z)⟩
  exact sval_of s _ z J (fun _ => j) fun k =>
    hJ.2 _ (Set.mem_iInter.1 (JetSer.top_le_preimage_comp (spMap ψ) r _ h' (show z ∈ ⊤ from trivial)) k)
end Read
end GlobalTheory.TransUnit
end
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
open GlobalTheory.PlaceInt.FormalPts GlobalTheory.LinkRel GlobalTheory.FrameBiextId
namespace GlobalTheory.TransUnit
section Model
variable {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [IsAdicComplete (maximalIdeal V) V] [CharZero V]
  {d : ℕ} {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} [StarRing (𝓞 E)] {B : FB V d (𝓞 E)}
  {k n : ℕ}
variable {t : SAB H (Sp V)} {x : ∀ m, jOG (𝟙 (Sp V)) d m 1 ⟶ t.G} {X : limO V d 1 ⟶ t.G} (hX : IsLimit x X)
variable {κ : Type} [Fintype κ] {tg : κ → (Sp (DualNumber V) ⟶ t.G.left)} {uvec : κ → Fin d → V}
  (hc : IsChartG t (𝟙 (Sp V)) d B.G.F B.A.act tg uvec x)
include hX hc
variable {j : t.PP.L.ι} (hj : ⊤ ≤ η[t.G].left ⁻¹ᵁ t.PP.L.U j)
include hj
theorem read_sec {k : ℤ} (s : LB.Sec (LPow t.G t.PP.L k (baseOver (Sp V)))) :
    ∃ S : PS V 1 d, ∀ (n : ℕ) (A : Type) [CommRing A] [Algebra V A]
    (ψ : PS V n d →ₐ[V] A) (z : Sp A) (J), Pref t.PP.L j z J → ∀ (a : Sm B n) (σ : overAt (𝟙 (Sp V)) A ⟶ baseOver (Sp V)),
      RegularGerm.sv t s (lift σ (Formalism.L2.Pj.homAt (𝟙 (Sp V)) ψ ≫ ptOf X a)).left z J = cstH z (ψ (evA ![a] S)) := by
  obtain ⟨S, hS⟩ := exists_read_sec (j := j) (φ := fun _ : Fin 1 => (snd (baseOver (Sp V)) t.G).left) (ε := fun _ => k) s
    (lift (toBase _) X).left (fun _ => range_mem hX hc _ hj (p := lift (toBase _) X ≫ snd _ _)
      ⟨Sm.gen B 0, ptOf_gen.trans (lift_snd _ _).symm⟩)
  refine ⟨S, fun n A _ _ ψ z J hJ a σ => Eq.trans ?_ (hS A (ψ.comp (evA ![a])) z J hJ)⟩
  rw [lift_base]
end Model
end GlobalTheory.TransUnit
end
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
open GlobalTheory.PlaceInt.FormalPts GlobalTheory.LinkRel GlobalTheory.FrameBiextId
namespace GlobalTheory.TransUnit
section Model
variable {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [IsAdicComplete (maximalIdeal V) V] [CharZero V]
  {d : ℕ} {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} [StarRing (𝓞 E)] {B : FB V d (𝓞 E)}
  {k n : ℕ}
variable {t : SAB H (Sp V)} {x : ∀ m, jOG (𝟙 (Sp V)) d m 1 ⟶ t.G} {X : limO V d 1 ⟶ t.G} (hX : IsLimit x X)
variable {κ : Type} [Fintype κ] {tg : κ → (Sp (DualNumber V) ⟶ t.G.left)} {uvec : κ → Fin d → V}
  (hc : IsChartG t (𝟙 (Sp V)) d B.G.F B.A.act tg uvec x)
include hX hc
variable {j : t.PP.L.ι} (hj : ⊤ ≤ η[t.G].left ⁻¹ᵁ t.PP.L.U j)
include hj
variable {e : ∀ m, FrTyG t (𝟙 (Sp V)) d x m} {ε₀ : PS V 2 d} (hε : PowGerm.IsEps t x e j ε₀)
include hε
omit hX hc hj hε
theorem model_unit {tg : Fin d → (Sp (DualNumber V) ⟶ t.G.left)}
    (hc : IsChartG t (𝟙 (Sp V)) d B.G.F B.A.act tg (fun j : Fin d => Pi.single j (1 : V)) x)
    (hf : IsFrameG t (𝟙 (Sp V)) d x B.G.F B.A.act B.ph1 B.ph2 B.sy B.ad e) {wP : PrimTyG t} (hP : IsPrimG t wP)
    (htr : FrTrunc t (𝟙 (Sp V)) d x e) (hs : Function.Surjective (t.G ⊗ t.G).hom.appTop.hom)
    {K : Type} [Field K] [Algebra ℚ K] [Algebra V K] [IsFractionRing V K] {h : PS K 2 d} (hh : B.IsCanonGauge K h)
    {Θ : PS V 3 d} {jo : PS V 1 d} (hΘ : IsTheta B K h H.w0 Θ) (hjo : IsIota B K h H.w0 jo) {k : ℕ} (hk : Odd k)
    {α : Fin d → V} (hα : Small α) (hαk : ∀ n, (Sm.const B α hα : Sm B n) ^ k = 1) (aV : baseOver (Sp V) ⟶ t.G)
    (haV : ∀ m : ℕ, ∃ ψ : Jet V (Fin 1 × Fin d) m →ₐ[V] V ⧸ maximalIdeal V ^ (m + 1),
      (∀ p, ψ (Ideal.Quotient.mk _ (MvPolynomial.X p)) = Ideal.Quotient.mk _ (α p.2)) ∧
      spMap (Ideal.Quotient.mk (maximalIdeal V ^ (m + 1))) ≫ aV.left =
        spMap (ψ : Jet V (Fin 1 × Fin d) m →+* V ⧸ maximalIdeal V ^ (m + 1)) ≫ (x m).left) :
    ∃ (U : ThetaGrp t.G t.PP.L (k : ℤ) (baseOver (Sp V))) (u : PS V 1 d), SymLift t.G t.PP.L (k : ℤ) k aV U ∧
      TrUnit B Θ jo k α u ∧ ∀ (f : PS V 1 d) (σ σ' : LB.Sec (LPow t.G t.PP.L (k : ℤ) (baseOver (Sp V)))),
        IsGermG t (𝟙 (Sp V)) d x B.A.act e wP k σ f → IsActOf t.G t.PP.L (k : ℤ) U σ σ' →
        IsGermG t (𝟙 (Sp V)) d x B.A.act e wP k σ' (u * shift B.G.F (fun _ => α) f) := by
  obtain ⟨X, hX⟩ := GlobalTheory.T.exists_powerSeries_limit_of_compatible_jetPoints V t.G d x hc.trunc
  let a : ∀ n, Sm B n := fun n => Sm.const B α hα
  have ha : ∀ n, toBase _ ≫ aV = ptOf X (a n) := fun n => Over.OverMorphism.ext
    ((congrArg (· ≫ aV.left) (Category.comp_id _)).trans (GlobalTheory.T.constantSection_eq_limitChart_point V d _ B t.G x X hX α hα aV.left haV n).symm)
  have hak : aV ^ k = 1 := by
    have q : toBase (limO V d 0) ≫ aV ^ k = 1 := by
      rw [MonObj.comp_pow, ha]
      exact (map_pow (ptH hX hc 0) _ _).symm.trans ((congrArg _ (hαk 0)).trans (map_one _))
    let s : baseOver (Sp V) ⟶ limO V d 0 := Over.homMk (spMap (MvPowerSeries.constantCoeff : PS V 0 d →+* V)) (by
      show spMap _ ≫ spMap _ ≫ 𝟙 _ = 𝟙 _
      rw [Category.comp_id, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← Spec.map_id]
      congr 2)
    have := congrArg (s ≫ ·) q
    simp only [← Category.assoc, MonObj.comp_one] at this
    rwa [base_ext (s ≫ _) (𝟙 _), Category.id_comp] at this
  obtain ⟨U, hU⟩ := GlobalTheory.T.exists_symmetric_lift_odd_order_localRing E H V t hs k hk aV hak
  obtain ⟨j, hj0⟩ := Geo.Tor.exists_chart t.PP.isLB (η[t.G].left (closedPoint V))
  have hj : ⊤ ≤ η[t.G].left ⁻¹ᵁ t.PP.L.U j :=
    ((IsLocalRing.closedPoint_mem_iff (R := V) (η[t.G].left ⁻¹ᵁ t.PP.L.U j)).1 hj0).ge
  obtain ⟨ε₀, hε⟩ := LinkEps.linkEps E H V t d _ _ _ _ _ _ tg x e wP hc hf hP htr j hj
  obtain ⟨ε, hε'⟩ := isUnit_eps hc hj hε
  obtain ⟨ρ, hρ⟩ := read_prim hX hc hj wP
  obtain ⟨θ, hθ⟩ := read_cub hX hc hj
  obtain ⟨φ, hφ⟩ := read_lift hX hc hj U (a 1) (hU.pt_eq ▸ ha 1)
  obtain ⟨⟨p₁, h₁, x₁⟩, p₂, h₂, x₂⟩ := exists_unit_ph (B := B)
  have cd := fun n (a b c : Sm B n) => cub_diff hX hc hj hε hf hε' h₁ h₂ hθ a b c
  have hθ' : ∀ n (i : (z : Sp (PS V n d)) × {J // Pref t.PP.L j z J}) (a b c : Sm B n),
      cubV t.cub (T := limO V d n) i.1 i.2.1 (ptH hX hc n a) (ptH hX hc n b) (ptH hX hc n c) = gu i.1 (u3 θ a b c) :=
    fun n i a b c => by
      have := hθ n _ (AlgHom.id V _) i.1 i.2.1 i.2.2 a b c
      simp only [homAt_id_comp] at this
      exact this
  have LL : ∀ n, LiftLaws (u3 θ) (u1 ρ) (u1 φ) (Sm.act B H.w0) (a n) k := fun n =>
    LiftLaws.pull (ptH hX hc n) (fun i : (z : Sp (PS V n d)) × {J // Pref t.PP.L j z J} => gu i.1)
      (fun u v => unit_ext_pref j) (w' := fun p => p ≫ t.act.act H.w0)
      (ρ' := fun i p => val wP p.left i.1 i.2.1)
      (φ' := fun i p => CommPairing.tval U (lift (toBase _) p).left i.1 i.2.1)
      (fun p => (ptOf_act hX hc _ p).symm) (hθ' n)
      (fun i p => by
        have := hρ n _ (AlgHom.id V _) i.1 i.2.1 i.2.2 p
        rw [homAt_id_comp] at this
        exact this)
      (fun i p => by
        have := hφ n _ (AlgHom.id V _) i.1 i.2.1 i.2.2 p (toBase _)
        rw [homAt_id_comp] at this
        exact this)
      (fun i => by
        have := GlobalTheory.T.symmetricLift_order_symmetry_multiplicativity E H _ t hs wP hP.1 k aV U hU (limO V d n) (toBase _) i.1 i.2.1 i.2.2.1
        rw [ha] at this
        exact this)
  have e₁ : ∀ n (z : Sm B n), u2 ε 1 z = 1 := fun n z => by
    have q : u3 θ 1 1 z = 1 := unit_ext_pref j fun i => by
      rw [← hθ', map_one, map_one]; exact (isCub_cubV t.cub i.2.2.1).face _ _
    have := (cd n 1 1 z).1
    rw [q, x₁, _root_.one_mul, _root_.one_mul, div_mul_cancel_left] at this
    exact inv_eq_one.1 this.symm
  have e₂ : ∀ n (z : Sm B n), u2 ε z 1 = 1 := fun n z => by
    have q : u3 θ z 1 1 = 1 := unit_ext_pref j fun i => by
      rw [← hθ', map_one, map_one]; exact (isCub_cubV t.cub i.2.2.1).face₂ _ _
    have := (cd n z 1 1).2
    rw [q, x₂, _root_.one_mul, _root_.one_mul, div_mul_cancel_left] at this
    exact inv_eq_one.1 this.symm
  let u : ∀ n, Sm B n → (PS V n d)ˣ := fun n => trU (u1 ρ) (u1 φ) (u2 ε) (Sm.act B H.w0) (a n) k
  have TL := fun n => trU_laws (Sm.act B H.w0) (LL n) (hαk n) (fun x y z => (cd n x y z).1) (fun x y z => (cd n x y z).2)
    (e₁ n) (e₂ n)
  have sa : ∀ {m n} (b : Fin m → Sm B n), Sm.sub b (a m) = a n := fun b => Sm.sub_const b α hα
  have us : ∀ {m n} (b : Fin m → Sm B n) (p : Sm B m), evU b (u m p) = u n (Sm.sub b p) := fun b p => by
    simp only [u, trU, map_mul (evU _), map_div (evU _), map_pow (evU _), ← besselUnipotentSubgroup_zero_subsingleton, ← unitSeriesValueTwoPoints_substitution, Sm.sub_act,
      map_mul (Sm.sub _), sa]
  have ev1 : ∀ {n} (p : Sm B n), evA ![p] (u 1 (Sm.gen B 0)).val = (u n p).val := fun p =>
    congrArg Units.val ((us ![p] _).trans (congrArg _ (Sm.sub_gen _ 0)))
  have sh : ∀ f, shift B.G.F (fun _ => α) f = evA ![a 1 * Sm.gen B 0] f := fun f => by
    rw [mul_comm, smallPointsSubstitutionAlgHom_single_point]
    exact congrArg (evV · f) (funext fun i => by fin_cases i; rfl)
  refine ⟨U, (u 1 (Sm.gen B 0)).val, hU, ⟨Units.isUnit _, ?_, ?_, ?_⟩, fun f σ σ' hg hact => ?_⟩
  · have q := congrArg Units.val ((TL 2).1 (Sm.gen B 0) (Sm.gen B 1))
    have r := GlobalTheory.T.eval_thetaSeries_mul_quadratic_partials V d _ B K h H.w0 hh p₁ p₂ h₁ h₂ Θ hΘ 2 (Sm.gen B 0) (Sm.gen B 1) (a 2)
    rw [Units.val_mul, Units.val_mul, Units.val_mul, Units.val_pow_eq_pow_val, ← Units.eq_inv_of_mul_eq_one_right r] at q
    rw [← evA_one (B := B), ev1]
    exact (congrArg (· * _) ((smallPointsSubstitutionAlgHom_single_point (Sm.gen B 0 * Sm.gen B 1) _).symm.trans (ev1 _))).trans (q.trans
      (congrArg₂ (· * ·) (congrArg₂ (· * ·) ((ev1 _).symm.trans (smallPointsSubstitutionAlgHom_single_point _ _)) ((ev1 _).symm.trans (smallPointsSubstitutionAlgHom_single_point _ _)))
        (congrArg (· ^ k) (smallPointsSubstitutionAlgHom_three_points _ _ _ _))))
  · have it : ∀ i : ℕ, (fun f : PS V 1 d => (u 1 (Sm.gen B 0)).val * shift B.G.F (fun _ => α) f)^[i] 1 =
        (∏ l ∈ Finset.range i, u 1 (a 1 ^ l * Sm.gen B 0)).val := fun i => by
      induction i with
      | zero => rfl
      | succ i ih =>
        rw [Function.iterate_succ_apply', ih, sh, ← evU_val, map_prod, Finset.prod_range_succ', pow_zero,
          _root_.one_mul, mul_comm, Units.val_mul]
        simp only [us, map_mul, map_pow, sa, Sm.sub_gen, Matrix.cons_val_zero, pow_succ, _root_.mul_assoc]
    rw [it, (TL 1).2.1, Units.val_one]
  · have q := congrArg Units.val (TL 0).2.2
    have r := GlobalTheory.T.eval_iotaSeries_eq_quadratic_inversion_partials V d _ B K h H.w0 hh p₁ p₂ h₁ h₂ jo hjo 0 (a 0)
    rw [Units.val_mul, Units.val_mul, Units.val_pow_eq_pow_val, ← r] at q
    rw [← evA_one (B := B), ev1]
    exact (congrArg₂ (· * ·) (congrArg (_ * · ^ k) (smallPointsSubstitutionAlgHom_single_point (a 0) _).symm)
      ((smallPointsSubstitutionAlgHom_single_point (a 0)⁻¹ _).symm.trans (ev1 _))).trans q
  · obtain ⟨f', hf'⟩ := germSt_holds E H _ t V (𝟙 _) d _ _ _ tg _ x _ _ _ _ e wP hc hf hP htr k σ'
    obtain ⟨S, hS⟩ := read_sec hX hc hj σ
    obtain ⟨S', hS'⟩ := read_sec hX hc hj σ'
    have g := germ_read hX hc hj hε hε' hρ hS hg
    have g' := germ_read hX hc hj hε hε' hρ hS' hf'
    have id1 : ∀ f : PS V 1 d, evA ![(Sm.gen B 0 : Sm B 1)] f = f := fun f =>
      (congrArg (evA · f) (funext fun j => by fin_cases j; rfl)).trans (evA_gen f)
    have key : S' = (u1 φ (Sm.gen B 0)).val * evA ![a 1 * Sm.gen B 0] S := cstH_ext fun z => by
      obtain ⟨J, hJ⟩ := exists_pref t.PP.L j t.PP.isLB z
      have q := twist_val hact (lift (toBase _) (ptOf X (Sm.gen B (0 : Fin 1)))).left z hJ.1
      have b₁ := hS' 1 _ (AlgHom.id V _) z J hJ (Sm.gen B 0) (toBase _)
      have b₂ := hS 1 _ (AlgHom.id V _) z J hJ (a 1 * Sm.gen B 0) (toBase _)
      have b₃ := hφ 1 _ (AlgHom.id V _) z J hJ (Sm.gen B 0) (toBase _)
      rw [homAt_id_comp] at b₁ b₂ b₃
      rw [← Over.comp_left, lift_transl, show toBase _ ≫ U.pt = ptOf X (a 1) from hU.pt_eq ▸ ha 1, ← ptOf_mul hX hc] at q
      rw [id1] at b₁
      rw [map_mul]
      exact b₁.symm.trans (q.trans (congrArg₂ (· * ·) (congrArg Units.val b₃) b₂))
    have : f' = (u 1 (Sm.gen B 0)).val * shift B.G.F (fun _ => α) f := by
      rw [g, g', map_mul, ← evU_val, map_pow, map_mul, ← besselUnipotentSubgroup_zero_subsingleton, ← unitSeriesValueTwoPoints_substitution, Sm.sub_act, Sm.sub_gen] at key
      rw [sh, (Units.eq_mul_inv_iff_mul_eq _).2 key]
      simp only [u, trU, Matrix.cons_val_zero, div_eq_mul_inv, mul_pow, inv_pow, mul_inv, Units.val_mul]
      ring
    exact this ▸ hf'
end Model
end GlobalTheory.TransUnit
end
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
open GlobalTheory.PlaceInt.FormalPts GlobalTheory.LinkRel GlobalTheory.FrameBiextId
namespace GlobalTheory.TransUnit
theorem exists_trUnit : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) [StarRing (𝓞 E)], (∀ a : 𝓞 E, star a = H.bar a) → ∀ (T : CDVR) (io : c.F →+* T.Fr) (y : IntFr Xo c T io) (C : IntegralChartA3 Xo c T io y), FrTrunc C.I.G (𝟙 (Sp T.V)) (chD C.ch) C.xT C.eT → ∀ B : FB T.V (chD C.ch) (𝓞 E), IsBT C B → ∀ (Θ : PS T.V 3 (chD C.ch)) (jo : PS T.V 1 (chD C.ch)), IsTheta B T.Fr (gaugeOf C) H.w0 Θ → IsIota B T.Fr (gaugeOf C) H.w0 jo → ∀ (k : ℕ), Odd k → ∀ (a : (ptO Xo (xOf y) ⟶ Xo.univ.t.G)) α, FormPt C a α → a ^ k = 1 → ∃ u : PS T.V 1 (chD C.ch), TrUnit B Θ jo k α u ∧ ∀ (F F' : SecN Xo (xOf y) k) (f : PS T.V 1 (chD C.ch)), Regular C k F → GermIs C k F f → Moves Xo a F F' → GermIs C k F' (u * shift B.G.F (fun _ => α) f) := by
  intro E _ _ _ H Dw l Xo c _ hstar T io y C hC B hB Θ jo hΘ hjo k hk a α hFP hak
  obtain ⟨f1, fu, fm, -, -⟩ := GlobalTheory.PlaceFormPt.formPt_spec E H Dw l Xo c hstar T io y C B hB
  have hh := ((integralBiext_gauge_eig_bound E H Dw l Xo c hstar T io y C).choose_spec.2 B hB).1
  have hα := hFP.1
  have hαk : ∀ n, (Sm.const B α hα : Sm B n) ^ k = 1 := by
    have cc : ∀ p : Sm B 0, (cpt fun i => MvPowerSeries.constantCoeff (p.1 i) : Pt T.V 0 (chD C.ch)) = p.1 :=
      fun p => funext fun i => MvPowerSeries.ext fun e => by
        obtain rfl : e = 0 := Subsingleton.elim _ _
        simp [cpt]
    have pw : ∀ i : ℕ, FormPt C (a ^ i) fun l => MvPowerSeries.constantCoeff (((Sm.const B α hα : Sm B 0) ^ i).1 l) := by
      intro i
      induction i with
      | zero => rw [pow_zero, pow_zero]; exact (congrArg (FormPt C 1) (funext fun l => map_zero MvPowerSeries.constantCoeff)).mpr f1
      | succ i ih => rw [pow_succ]; exact fm _ _ _ _ _ ih hFP (by rw [cc, cc, pow_succ]; rfl)
    have z := (fu _ _ _ _ (pw k) f1).1 hak
    have z0 : (Sm.const B α hα : Sm B 0) ^ k = 1 := Subtype.ext (by
      rw [← cc, z]; exact funext fun i => map_zero _)
    intro n
    rw [← Sm.sub_const (Fin.elim0 : Fin 0 → Sm B n), ← map_pow, z0, map_one]
  obtain ⟨-, aV, r, h0, r0, r1, r2, hψ⟩ := hFP
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hB
  obtain ⟨U, u, hU, hu, hg⟩ := model_unit (B := B) (t := C.I.G) (x := C.xT) (e := C.eT) (b1 ▸ b2 ▸ C.chartT)
    (b1 ▸ b2 ▸ b3 ▸ b4 ▸ b5 ▸ b6 ▸ C.frameT) C.primT hC
    (ModelSquareFunctions.surjective_appTop_square E H Dw l Xo c T io y.1 C.I) hh hΘ hjo hk hα hαk
    (Over.homMk aV h0) hψ
  refine ⟨u, hu, fun F F' f hF hf hm => GlobalTheory.T.germ_symmetricTranslate_fibre_eq_model E H Dw l Xo c hstar T io y C hC k hk a _ r r0 r1 r2 U hU F F' f _
    hF hf hm fun σ σ' => ?_⟩
  rw [← b2]
  exact hg f σ σ'
end GlobalTheory.TransUnit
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
theorem _root_.GlobalTheory.T.exists_translateUnit_symmetric_formalGroup_point : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) [StarRing (𝓞 E)], (∀ a : 𝓞 E, star a = H.bar a) → ∀ (T : CDVR) (io : c.F →+* T.Fr) (y : IntFr Xo c T io) (C : IntegralChartA3 Xo c T io y), FrTrunc C.I.G (𝟙 (Sp T.V)) (chD C.ch) C.xT C.eT → ∀ B : FB T.V (chD C.ch) (𝓞 E), IsBT C B → ∀ (Θ : PS T.V 3 (chD C.ch)) (jo : PS T.V 1 (chD C.ch)), IsTheta B T.Fr (gaugeOf C) H.w0 Θ → IsIota B T.Fr (gaugeOf C) H.w0 jo → ∀ (k : ℕ), Odd k → ∀ (a : (ptO Xo (xOf y) ⟶ Xo.univ.t.G)) α, FormPt C a α → a ^ k = 1 → ∃ u : PS T.V 1 (chD C.ch), TrUnit B Θ jo k α u ∧ ∀ (F F' : SecN Xo (xOf y) k) (f : PS T.V 1 (chD C.ch)), Regular C k F → GermIs C k F f → Moves Xo a F F' → GermIs C k F' (u * shift B.G.F (fun _ => α) f) := by
  first | exact @GlobalTheory.TransUnit.exists_trUnit | exact GlobalTheory.TransUnit.exists_trUnit | (intros; apply GlobalTheory.TransUnit.exists_trUnit <;> assumption)
end
section
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.SplitKernel
section Completion
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G.Chart GlobalTheory.JetSer MvPowerSeries
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ (PS Pt ev comp1)
attribute [local instance] Over.cartesianMonoidalCategory
variable {V : Type} [CommRing V] {G : Over (Spec (CommRingCat.of V))} [GrpObj G] {d : ℕ}
theorem exists_expansion {x : Fam G (Fin d)} (hu : IsUnivChart G d x) (C : Chart G) :
    ∃ τ : Γ(G.left, C.U) →ₐ[V] MvPowerSeries (Fin d) V, ∀ m,
      ∃ h : Γ(G.left, C.U) →ₐ[V] JetR V (Fin d) m, x m = pt C h ∧ ∀ s, toJet m (τ s) = h s := by
  obtain ⟨J1, -, J3, J4, -⟩ := jetAlg V (Fin d)
  choose h hh using exists_jet_pt hu C
  choose T hT hT' using J1
  have hc : ∀ m, (jetTruncR V (Fin d) m).comp (h (m + 1)) = h m := fun m =>
    pt_injective C (by rw [← spMap_pt, ← hh, ← hh, hu.1 m])
  choose τ hτ using fun s => J4 (fun m => h m s) fun m => DFunLike.congr_fun (hc m) s
  have hτ' : ∀ s m, T m (τ s) = h m s := fun s m => (hT m _).trans (hτ s m)
  have ext : ∀ g g', (∀ m, T m g = T m g') → g = g' := fun g g' H =>
    J3 g g' fun m => by rw [← hT, ← hT, H]
  refine ⟨⟨⟨⟨⟨τ, ext _ _ fun m => ?_⟩, fun a b => ext _ _ fun m => ?_⟩, ext _ _ fun m => ?_,
    fun a b => ext _ _ fun m => ?_⟩, fun c => ext _ _ fun m => ?_⟩, fun m => ⟨h m, hh m, fun s => hτ s m⟩⟩
  · simp only [hτ', map_one]
  · simp only [hτ', map_mul]
  · simp only [hτ', map_zero]
  · simp only [hτ', map_add]
  · simp only [hτ', AlgHom.commutes]
end Completion
end GlobalTheory.SplitKernel
end
end
section
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.SplitKernel
section Completion
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G.Chart GlobalTheory.JetSer MvPowerSeries
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ (PS Pt ev comp1)
attribute [local instance] Over.cartesianMonoidalCategory
variable {V : Type} [CommRing V] {G : Over (Spec (CommRingCat.of V))} [GrpObj G] {d : ℕ}
theorem jet_surjective {x : Fam G (Fin d)} (hu : IsUnivChart G d x) (C : Chart G) (m : ℕ)
    (h : Γ(G.left, C.U) →ₐ[V] JetR V (Fin d) m) (hx : x m = pt C h) : Function.Surjective h := by
  have hk : RingHom.ker ((jetAug V (Fin d) m).comp h.range.val) ^ (m + 1) = ⊥ := by
    have h1 : RingHom.ker ((jetAug V (Fin d) m).comp h.range.val) =
        (RingHom.ker (jetAug V (Fin d) m)).comap h.range.val := rfl
    rw [h1, eq_bot_iff]
    refine (Ideal.le_comap_pow _ _).trans' le_rfl |>.trans ?_
    rw [ker_jetAug_pow]
    intro a ha
    exact Subtype.ext ha
  have hv : h.range.val.comp h.rangeRestrict = h := rfl
  obtain ⟨ψ, ⟨h1, h2⟩, -⟩ := hu.2.2 h.range _ m hk (pt C h.rangeRestrict) (by
    rw [spMap_pt, AlgHom.comp_assoc, hv, ← spMap_pt, ← hx, spMap_jetAug_alt hu])
  obtain ⟨ψ₀, -, hψ₀⟩ := hu.2.2 (JetR V (Fin d) m) (jetAug V (Fin d) m) m (ker_jetAug_pow _ m) (x m)
    (spMap_jetAug_alt hu m)
  have e1 := hψ₀ (AlgHom.id V _) ⟨rfl, by
    have : spMap (R₀ := V) (AlgHom.id V (JetR V (Fin d) m)) = 𝟙 _ := by
      apply Over.OverMorphism.ext
      rw [spMap_left]
      exact Spec.map_id _
    rw [this, Category.id_comp]⟩
  have e2 := hψ₀ (h.range.val.comp ψ) ⟨by rw [← AlgHom.comp_assoc, h1], by
    rw [← spMap_comp, Category.assoc, ← h2, spMap_pt, hv, hx]⟩
  intro z
  have : h.range.val (ψ z) = z := DFunLike.congr_fun (e2.trans e1.symm) z
  obtain ⟨s, hs⟩ := (ψ z).2
  exact ⟨s, hs.trans this⟩
end Completion
end GlobalTheory.SplitKernel
end
end
section
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.SplitKernel
section Completion
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G.Chart GlobalTheory.JetSer MvPowerSeries
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ (PS Pt ev comp1)
attribute [local instance] Over.cartesianMonoidalCategory
variable {V : Type} [CommRing V] {G : Over (Spec (CommRingCat.of V))} [GrpObj G] {d : ℕ}
theorem exists_completion [IsLocalRing V] {x : Fam G (Fin d)} (hu : IsUnivChart G d x) :
    ∃ (C : Chart G) (σ : Γ(G.left, C.U) →ₐ[V] PS V 1 d),
      (∀ (m : ℕ) (g : PS V 1 d), ∃ s, g - σ s ∈ Ideal.span (Set.range (X : Fin 1 × Fin d → PS V 1 d)) ^ (m + 1)) ∧
      ∀ (f : G ⟶ G) (φ : Pt V 1 d), IsMapOf x x f φ → ∀ (Ω : Type) [CommRing Ω] [Algebra V Ω]
        (χ : PS V 1 d →ₐ[V] Ω), (∀ j, χ (φ j) = 0) → pt C (χ.comp σ) ≫ f = 1 := by
  obtain ⟨C⟩ := exists_chart G
  obtain ⟨τ, hτ⟩ := exists_expansion hu C
  choose h hh hτ using hτ
  have hp : ∀ j, constantCoeff (ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ.pt V (n := 1) d 0 j) = 0 :=
    ReciprocityTheory.ChartRestriction.G.TB.WickVanishing.gp_pt 0
  obtain ⟨J1, J2, J3, -, J5⟩ := jetAlg V (Fin 1 × Fin d)
  choose T hT hT' using J1
  have key : ∀ (a : Pt V 1 d) (ha : ∀ j, constantCoeff (a j) = 0) (m : ℕ)
      (ψ : JetR V (Fin d) m →ₐ[V] JetR V (Fin 1 × Fin d) m), (∀ j, ψ (zR m j) = toJet m (a j)) →
      spMap ψ ≫ x m = pt C ((T m).comp ((subA a ha).comp τ)) := fun a ha m ψ hψ => by
    rw [hh, spMap_pt]
    congr 1
    ext s
    rw [AlgHom.comp_apply, AlgHom.comp_apply, AlgHom.comp_apply, hT, subA_apply, ← hτ,
      (J5 (Fin d) a ha m).2 ψ hψ]
  refine ⟨C, (subA _ hp).comp τ, fun m g => ?_, fun f φ hφ Ω _ _ χ hχ => ?_⟩
  · have hq : HasSubst (fun p : Fin 1 × Fin d => (X p.2 : MvPowerSeries (Fin d) V)) :=
      hasSubst_of_constantCoeff_zero fun p => by simp
    obtain ⟨s, hs⟩ := jet_surjective hu C m (h m) (hh m) (toJet m (subst (fun p : Fin 1 × Fin d => (X p.2 : MvPowerSeries (Fin d) V)) g))
    have e : subA _ hp (subst (fun p : Fin 1 × Fin d => (X p.2 : MvPowerSeries (Fin d) V)) g) = g := by
      rw [subA_apply, subst_comp_subst_apply hq (hasSubst_of_constantCoeff_zero hp)]
      have : (fun p : Fin 1 × Fin d => subst (ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ.pt V (n := 1) d 0)
          (X p.2 : MvPowerSeries (Fin d) V)) = X := by
        funext ⟨i, j⟩
        rw [subst_X (hasSubst_of_constantCoeff_zero hp), Subsingleton.elim i 0]
        rfl
      rw [this]
      exact congrFun subst_self g
    refine ⟨s, ?_⟩
    have := sub_mem_of_toJet_eq (subA _ hp) (J := Ideal.span (Set.range (X : Fin 1 × Fin d → PS V 1 d)))
      (fun i => by rw [subA_X]; exact Ideal.subset_span ⟨(0, i), rfl⟩) m (hs.symm.trans (hτ m s).symm)
    rwa [e] at this
  · have hrep : Rep x (ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ.pt V (n := 1) d 0)
        (fun m => pt C ((T m).comp ((subA _ hp).comp τ))) := ⟨hp, fun m => by
      obtain ⟨ψ, hψ⟩ := (J5 (Fin d) _ hp m).1
      exact ⟨ψ, hψ, (key _ hp m ψ hψ).symm⟩⟩
    have h2 := hφ.2 1 _ _ hrep
    rw [ReciprocityTheory.ChartRestriction.G.TB.WickVanishing.gt_comp1_pt_right] at h2
    have h3 : ∀ m, spMap (T m) ≫ (pt C ((subA _ hp).comp τ) ≫ f) = pt C ((T m).comp ((subA φ hφ.1).comp τ)) :=
      fun m => by
        obtain ⟨ψ, hψ, e⟩ := h2.2 m
        rw [← Category.assoc, spMap_pt, ← key φ hφ.1 m ψ hψ]
        exact e
    have hs : Function.Surjective ((jetAug V (Fin 1 × Fin d) 0).comp (T 0)) := fun c =>
      ⟨algebraMap V _ c, AlgHom.commutes _ c⟩
    obtain ⟨h', hh'⟩ := exists_pt C (pt C ((subA _ hp).comp τ) ≫ f) (le_preimage_of_local C _ hs _ _ (by
      rw [← spMap_comp, Category.assoc, h3, spMap_pt]))
    have h4 : h' = (subA φ hφ.1).comp τ := by
      ext1 s
      refine J3 _ _ fun m => ?_
      have := h3 m
      rw [hh', spMap_pt] at this
      rw [← hT, ← hT]
      exact DFunLike.congr_fun (pt_injective C this) s
    have h5 : (jetAug V (Fin d) 0).comp (h 0) = (Algebra.ofId V V).comp (eps C) :=
      pt_injective C (by rw [← spMap_pt, ← hh, spMap_jetAug_alt hu, pt_eps])
    rw [← spMap_pt, Category.assoc, hh', h4, spMap_pt, ← pt_eps C Ω]
    congr 1
    ext s
    have h6 := GlobalTheory.algHom_sub_constantCoeff_mem (χ.comp (subA φ hφ.1)) (K := ⊥)
      (fun i => by rw [AlgHom.comp_apply, subA_X, hχ]; exact zero_mem _) (τ s)
    rw [Ideal.mem_bot, sub_eq_zero] at h6
    have h7 : constantCoeff (τ s) = eps C s := by
      rw [← ((jetAlg V (Fin d)).2.1 0 (τ s)).2, hτ]
      exact DFunLike.congr_fun h5 s
    rw [h7] at h6
    exact h6
end Completion
end GlobalTheory.SplitKernel
end
end
section
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.SplitKernel
section Algebra
open IsLocalRing MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.PlaceInt
open ReciprocityTheory.ChartRestriction.G.TB (dLin)
variable {V : Type} [CommRing V] {d : ℕ}
variable {O : Type} [CommRing O] [StarRing O]
theorem kills_of_unit_mul [IsLocalRing V] (B : FB V d O) (N M : ℕ) (hN : IsUnit (N : V)) {S : Type} [CommRing S]
    [Algebra V S] (χ : PS V 1 d →ₐ[V] S) (h : ∀ i, χ (B.A.act ((N * M : ℕ) : O) i) = 0) (i : Fin d) :
    χ (B.A.act (M : O) i) = 0 := by
  have hs : HasSubst (fun p : Fin 1 × Fin d => (![B.A.act (M : O)] : Fin 1 → Pt V 1 d) p.1 p.2) :=
    hasSubst_of_constantCoeff_zero fun p => by simp [B.A.const]
  have hk : Ideal.span (Set.range (B.A.act (N : O))) ≤ RingHom.ker (χ.comp (substAlgHom hs)) := by
    rw [Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    have := h j
    rw [Nat.cast_mul, B.A.mul_act] at this
    rw [SetLike.mem_coe, RingHom.mem_ker, AlgHom.comp_apply, substAlgHom_apply]
    exact this
  have := hk (span_X_le_span_act B N hN (Ideal.subset_span ⟨(0, i), rfl⟩))
  rwa [RingHom.mem_ker, AlgHom.comp_apply, substAlgHom_X] at this
end Algebra
end GlobalTheory.SplitKernel
end
end
section
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.SplitKernel
section Algebra
open IsLocalRing MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.PlaceInt
open ReciprocityTheory.ChartRestriction.G.TB (dLin)
variable {V : Type} [CommRing V] {d : ℕ}
variable {O : Type} [CommRing O] [StarRing O]
theorem kills_of_matV [IsDomain V] [IsDiscreteValuationRing V] [IsAdicComplete (maximalIdeal V) V] [CharZero V]
    (B : FB V d O) {n : ℕ} (mu mu' : Matrix (Fin n) (Fin n) O) (N M : ℕ) (hN : IsUnit (N : V))
    (hmu : mu' * mu = ((N * M : ℕ) : O) • (1 : Matrix (Fin n) (Fin n) O)) {S : Type} [CommRing S] [Algebra V S]
    (χ : PS V n d →ₐ[V] S) (h : ∀ b i, χ (matV B mu (fun j => pt V d j) b i) = 0) (b : Fin n) :
    ∃ ψ : PS V 1 d →ₐ[V] PS V n d, (∀ i, ψ (X (0, i)) = X (b, i)) ∧ (∀ f, evV ![pt V d b] f = ψ f) ∧
      ∀ i, χ (ψ (B.A.act (M : O) i)) = 0 := by
  have hp : ∀ (b : Fin n) i, constantCoeff (pt V (n := n) d b i) ∈ maximalIdeal V := fun b i => by simp [pt]
  obtain ⟨ψ, h1, h2⟩ := (evC_spec V (Fin 1 × Fin d) (Fin n × Fin d) Unit
    (fun p => (![pt V d b] : Fin 1 → Pt V n d) p.1 p.2) (fun p => by simpa using hp b p.2)).1
  refine ⟨ψ, fun i => h1 (0, i), h2, kills_of_unit_mul B N M hN (χ.comp ψ) fun i => ?_⟩
  obtain ⟨l1, l2, -, l4, -, -⟩ := MatAct.matV_laws V d O B n n mu' mu _ _ hp hp
  have l0 := (MatAct.matV_laws V d O B n n mu mu _ _ hp hp).1
  obtain ⟨-, -, -, -, l5, l6, -⟩ := MatAct.matV_laws V d O B n n mu' mu _ _ l0 l0
  obtain ⟨ρ, r1, r2⟩ := (evC_spec V (Fin n × Fin d) (Fin n × Fin d) Unit
    (fun p => matV B mu (fun j => pt V d j) p.1 p.2) (fun p => l0 p.1 p.2)).1
  have e := GlobalTheory.algHom_sub_constantCoeff_mem (χ.comp ρ) (K := ⊥)
    (fun p => by rw [AlgHom.comp_apply, r1, h]; exact zero_mem _) (matV B mu' (fun j => pt V d j) b i)
  rw [l6, map_zero, sub_zero, Ideal.mem_bot, AlgHom.comp_apply, ← r2] at e
  have e2 := l5 b i
  rw [← l2, hmu, l4] at e2
  rw [AlgHom.comp_apply, ← h2]
  exact (congrArg χ e2).symm.trans e
end Algebra
end GlobalTheory.SplitKernel
end
end
section
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.SplitKernel
section Algebra
open IsLocalRing MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.PlaceInt
open ReciprocityTheory.ChartRestriction.G.TB (dLin)
variable {V : Type} [CommRing V] {d : ℕ}
theorem mem_range_of_dense [IsLocalRing V] [IsNoetherianRing V] [IsAdicComplete (maximalIdeal V) V]
    {σ ι : Type} [Finite σ] (f : ι → MvPowerSeries σ V)
    (hf : ∃ M : ℕ, Ideal.span (Set.range (X : σ → MvPowerSeries σ (ResidueField V))) ^ M ≤
      Ideal.span (Set.range fun j => MvPowerSeries.map (residue V) (f j)))
    {Ω : Type} [CommRing Ω] [Algebra V Ω] (χ : MvPowerSeries σ V →ₐ[V] Ω) (hχ : ∀ j, χ (f j) = 0) :
    (∀ g, IsIntegral V (χ g)) ∧
      ((∀ (m : ℕ) (g : MvPowerSeries σ V), ∃ g', χ g' ∈ (algebraMap V Ω).range ∧
        g - g' ∈ Ideal.span (Set.range (X : σ → MvPowerSeries σ V)) ^ (m + 1)) →
        ∀ g, χ g ∈ (algebraMap V Ω).range) := by
  have hfin : Module.Finite V (MvPowerSeries σ V ⧸ Ideal.span (Set.range f)) :=
    (GlobalTheory.FormalIsogeny.finiteReduction_iff.2 hf).finite_quotient
  have hker : Ideal.span (Set.range f) ≤ RingHom.ker χ := by
    rw [Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    exact hχ j
  let χ' := Ideal.Quotient.liftₐ (Ideal.span (Set.range f)) χ fun a ha => hker ha
  have hχ' : ∀ g, χ' (Ideal.Quotient.mk _ g) = χ g := fun g => rfl
  refine ⟨fun g => hχ' g ▸ (Algebra.IsIntegral.isIntegral (R := V) (Ideal.Quotient.mk _ g)).map χ', fun H => ?_⟩
  obtain ⟨M, hM⟩ := hf
  have hlift := GlobalTheory.span_X_pow_le_sup_of_residue V σ ι f M hM
  let N : Submodule V Ω := LinearMap.range χ'.toLinearMap
  have hN : ∀ g, χ g ∈ N := fun g => ⟨Ideal.Quotient.mk _ g, rfl⟩
  have hfg : N.FG := by
    rw [show N = Submodule.map χ'.toLinearMap ⊤ from (Submodule.map_top _).symm]
    exact Module.Finite.fg_top.map _
  have hm : ∀ v ∈ Ideal.map (C : V →+* MvPowerSeries σ V) (maximalIdeal V), ∀ r, χ (r * v) ∈ maximalIdeal V • N := by
    intro v hv
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨c, hc, rfl⟩ := hv
      intro r
      have : χ (r * C c) = c • χ r := by
        rw [map_mul, mul_comm, Algebra.smul_def, ← χ.commutes]; rfl
      rw [this]
      exact Submodule.smul_mem_smul hc (hN r)
    | zero => intro r; simp
    | add u v _ _ hu hv => intro r; rw [mul_add, map_add]; exact add_mem (hu r) (hv r)
    | smul a v _ hv => intro r; rw [smul_eq_mul, ← mul_assoc]; exact hv _
  have hle : N ≤ LinearMap.range (Algebra.linearMap V Ω) := by
    refine Submodule.le_of_le_smul_of_le_jacobson_bot (I := maximalIdeal V) hfg (maximalIdeal_le_jacobson _) ?_
    rintro _ ⟨q, rfl⟩
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective q
    obtain ⟨g', ⟨c, hc⟩, hg⟩ := H M g
    obtain ⟨u, hu, v, hv, e⟩ := Submodule.mem_sup.1 (hlift (Ideal.pow_le_pow_right (Nat.le_succ M) hg))
    have : χ g = χ g' + χ (1 * v) := by
      rw [one_mul, show g = g' + (u + v) by rw [e]; ring, map_add, map_add, show χ u = 0 from hker hu, zero_add]
    change χ g ∈ _
    rw [this]
    exact Submodule.add_mem_sup ⟨c, hc⟩ (hm v hv 1)
  exact fun g => hle (hN g)
end Algebra
end GlobalTheory.SplitKernel
end
end
section
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.SplitKernel
section Completion
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G.Chart GlobalTheory.JetSer MvPowerSeries
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ (PS Pt ev comp1)
attribute [local instance] Over.cartesianMonoidalCategory
variable {V : Type} [CommRing V] {G : Over (Spec (CommRingCat.of V))} [GrpObj G] {d : ℕ}
theorem range_le_of_descends (C : Chart G) {Ω K : Type} [Field Ω] [Algebra V Ω] [Field K] (ψ : K →+* Ω)
    (h : Γ(G.left, C.U) →ₐ[V] Ω) (a : Spec (CommRingCat.of K) ⟶ G.left)
    (ha : (pt C h).left = Spec.map (CommRingCat.ofHom ψ) ≫ a) (s : Γ(G.left, C.U)) : h s ∈ ψ.range := by
  have hU : ⊤ ≤ a ⁻¹ᵁ C.U := by
    intro p _
    let p₀ : ↥(Spec (CommRingCat.of Ω)) := closedPoint Ω
    have hp : (Spec.map (CommRingCat.ofHom ψ)).base p₀ = p :=
      Subsingleton.elim (α := PrimeSpectrum K) _ _
    have e := congrArg (fun y => y.base p₀) ha
    simp only [pt_left, Scheme.Hom.comp_apply] at e
    show a p ∈ C.U
    rw [← hp, ← e]
    exact C.hU.range_fromSpec.subset (Set.mem_range_self _)
  rw [← chart_eq C a hU, pt_left, ← Category.assoc, cancel_mono, ← Spec.map_comp] at ha
  have := congrArg (fun q => q.hom s) (Spec.map_injective ha)
  exact ⟨_, this.symm⟩
end Completion
end GlobalTheory.SplitKernel
end
end
section
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.SplitKernel
section Main
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.PtTie
open ReciprocityTheory.ChartRestriction.G.TB (dAct dLin)
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.PlaceInt
theorem splitKer_of_allRat : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) [StarRing (𝓞 E)], (∀ a : 𝓞 E, star a = H.bar a) → ∀ (T : CDVR) (io : c.F →+* T.Fr) (y : IntFr Xo c T io) (C : IntegralChartA3 Xo c T io y), Good3 C → ∀ B : FB T.V (chD C.ch) (𝓞 E), IsBT C B → ∀ (ℓ : ℕ), ℓ.Prime → ¬ IsUnit (ℓ : T.V) → ∀ (n : ℕ) (mu mu' : Matrix (Fin n) (Fin n) (𝓞 E)) (k M : ℕ), Nat.Coprime k ℓ → 0 < M → mu' * mu = ((k * M : ℕ) : 𝓞 E) • (1 : Matrix (Fin n) (Fin n) (𝓞 E)) → AllRat Xo (xOf y) M → SplitKer B mu ∧ ∀ α ∈ kerM B mu, ∀ a : Fin n → (ptO Xo (xOf y) ⟶ Xo.univ.t.G), (∀ b, FormPt C (a b) (α b)) → ∀ b, (∃ j : ℕ, a b ^ (ℓ ^ j) = 1) := by
  intro E _ _ _ H Dw l Xo c inst hstar T io y C hC B hB ℓ hℓ hu n mu mu' k M hk hM hmu hrat
  have hfh := GlobalTheory.PlaceFinHt.finHt_of_good E H Dw l Xo c hstar T io y C hC B hB
  obtain ⟨p1, p2, -, p4, -⟩ := GlobalTheory.PlaceFormPt.formPt_spec E H Dw l Xo c hstar T io y C B hB
  refine ⟨fun Ω _ _ hinj χ hχ p => ?_, fun α hα a ha b => ?_⟩
  · obtain rfl := GlobalTheory.PowGerm.starSt E H inst hstar
    letI := H.starRing
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hB
    obtain ⟨x, hx, hm⟩ := GlobalTheory.PowGerm.univConv T.V C.I.G.G _ C.xT
      (GlobalTheory.PowGerm.univSt_holds E H Dw l Xo c T io y C) _ (GlobalTheory.PowGerm.oneCol _)
    have hc := C.chartT
    have hf := C.frameT
    rw [← h1, ← h2] at hc
    rw [← h1, ← h2, ← h3, ← h4, ← h5, ← h6] at hf
    have hl := (GlobalTheory.LinkLaw.linkLaw E H T.V C.I.G _ B C.tgT C.xT C.eT C.wPT hc hf C.primT x hx hm).2 (M : 𝓞 E)
    obtain ⟨ψ, hψ, -, hkill⟩ := kills_of_matV B mu mu' k M (isUnit_natCast_of_coprime hk hu) hmu χ hχ p.1
    obtain ⟨U, σ, hd, hσ⟩ := exists_completion hx
    have hw := hσ _ _ hl Ω (χ.comp ψ) hkill
    rw [GlobalTheory.PlaceFinHt.oact_natCast, MonObj.comp_pow, Category.comp_id] at hw
    let j0 : T.Fr →+* Ω := IsFractionRing.lift hinj
    have hj0 : ∀ v, j0 (algebraMap T.V T.Fr v) = algebraMap T.V Ω v := fun v => IsFractionRing.lift_algebraMap hinj v
    obtain ⟨a, ha⟩ := descends_of_allRat C.I.m1 C.I.m2 hrat j0 (RingHom.ext hj0) _ hw
    obtain ⟨hint, hall⟩ := mem_range_of_dense (B.A.act (M : 𝓞 E)) (hfh M hM) (χ.comp ψ) hkill
    have := hall (fun m g => ?_) (MvPowerSeries.X (0, p.2))
    · rwa [AlgHom.comp_apply, hψ] at this
    · obtain ⟨s, hs⟩ := hd m g
      refine ⟨σ s, ?_, hs⟩
      obtain ⟨z, hz⟩ := range_le_of_descends U j0 _ a ha s
      have hz' : IsIntegral T.V z := by
        have := hint (σ s)
        rw [show (χ.comp ψ) (σ s) = j0 z from hz.symm] at this
        exact (isIntegral_algHom_iff (⟨j0, hj0⟩ : T.Fr →ₐ[T.V] Ω) j0.injective).1 this
      obtain ⟨v, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 hz'
      exact ⟨v, (hj0 v).symm.trans hz⟩
  · obtain ⟨j, M', hM', rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hM.ne' ℓ hℓ.ne_one
    have hN : IsUnit ((k * M' : ℕ) : T.V) := isUnit_natCast_of_coprime
      (Nat.Coprime.mul_left hk ((Nat.Prime.coprime_iff_not_dvd hℓ).2 hM').symm) hu
    have hx : ∀ b i, MvPowerSeries.constantCoeff ((fun j => cpt (n := 0) (α j)) b i) ∈ maximalIdeal T.V :=
      fun b i => by simpa [cpt] using hα.1 b i
    obtain ⟨⟨χ, c1, c2⟩, -⟩ := evC_spec T.V (Fin n × Fin (chD C.ch)) (Fin 0 × Fin (chD C.ch)) Unit
      (fun s => cpt (n := 0) (α s.1) s.2) (fun s => hx s.1 s.2)
    obtain ⟨ψ, hψ, hψ', hkill⟩ := kills_of_matV B mu mu' (k * M') (ℓ ^ j) hN
      (by rw [hmu]; congr 2; ring) χ (fun b i => by
        rw [← c2]
        exact ((MatAct.matV_laws T.V _ _ B n 0 mu mu _ _ hx hx).2.2.2.2.1 b i).trans
          (congrFun (congrFun hα.2 b) i)) b
    have hz : (cpt 0 : Pt T.V 0 (chD C.ch)) = compV (B.A.act ((ℓ ^ j : ℕ) : 𝓞 E)) (cpt (α b)) := by
      funext i
      have e := (evC_spec T.V (Fin 1 × Fin (chD C.ch)) (Fin n × Fin (chD C.ch)) (Fin 0 × Fin (chD C.ch))
        (fun p => (![pt T.V (chD C.ch) b] : Fin 1 → Pt T.V n (chD C.ch)) p.1 p.2)
        (fun p => by simp [pt])).2.2.2 (fun s => cpt (n := 0) (α s.1) s.2) (fun s => hx s.1 s.2)
        (B.A.act ((ℓ ^ j : ℕ) : 𝓞 E) i)
      have e' := hkill i
      rw [← hψ', ← c2] at e'
      have e'' := e'.symm.trans e
      refine ((map_zero _).trans e'').trans ?_
      unfold compV evV
      congr 1
      funext p
      rw [c2]
      obtain ⟨z, q⟩ := p
      obtain rfl : z = 0 := Subsingleton.elim _ _
      exact c1 (b, q)
    refine ⟨j, ?_⟩
    have := (p2 _ _ _ _ (p4 _ _ _ _ (ha b) hz) p1).2 rfl
    rwa [GlobalTheory.PlaceFinHt.oact_natCast, MonObj.comp_pow, Category.comp_id] at this
end Main
end GlobalTheory.SplitKernel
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
theorem _root_.GlobalTheory.T.splitKernel_formalGroup_of_rational_torsion : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) [StarRing (𝓞 E)], (∀ a : 𝓞 E, star a = H.bar a) → ∀ (T : CDVR) (io : c.F →+* T.Fr) (y : IntFr Xo c T io) (C : IntegralChartA3 Xo c T io y), Good3 C → ∀ B : FB T.V (chD C.ch) (𝓞 E), IsBT C B → ∀ (ℓ : ℕ), ℓ.Prime → ¬ IsUnit (ℓ : T.V) → ∀ (n : ℕ) (mu mu' : Matrix (Fin n) (Fin n) (𝓞 E)) (k M : ℕ), Nat.Coprime k ℓ → 0 < M → mu' * mu = ((k * M : ℕ) : 𝓞 E) • (1 : Matrix (Fin n) (Fin n) (𝓞 E)) → AllRat Xo (xOf y) M → SplitKer B mu ∧ ∀ α ∈ kerM B mu, ∀ a : Fin n → (ptO Xo (xOf y) ⟶ Xo.univ.t.G), (∀ b, FormPt C (a b) (α b)) → ∀ b, (∃ j : ℕ, a b ^ (ℓ ^ j) = 1) := by
  first | exact @GlobalTheory.SplitKernel.splitKer_of_allRat | exact GlobalTheory.SplitKernel.splitKer_of_allRat | (intros; apply GlobalTheory.SplitKernel.splitKer_of_allRat <;> assumption)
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
namespace GlobalTheory.PlaceInt.FormSum
open GlobalTheory.PlaceInt.ShiftPf
private theorem isLinearMap_nabValN {R : Type} [CommRing R] {d : ℕ} {O : Type} [CommRing O] [StarRing O] (B : FB R d O)
    (k : Type) [CommRing k] [Algebra ℚ k] [Algebra R k] (h : PS k 2 d) (w0 : O) (m : ℕ) {n : ℕ} {Ix : Type} [Fintype Ix]
    (cp : Ix → Fin n) (u : Ix → Fin d → k) (P : MvPolynomial Ix k) :
    IsLinearMap k (fun f : PS k n d => nabValN B k h w0 m f cp u P) := by
  have hD := fun mo => GlobalTheory.PowGerm.NabJet.isLinearMap_DmonN (B.FK k) cp u mo
  refine ⟨fun f g => ?_, fun a f => ?_⟩
  · show nabValN B k h w0 m (f + g) cp u P = nabValN B k h w0 m f cp u P + nabValN B k h w0 m g cp u P
    unfold nabValN
    rw [GlobalTheory.PowGerm.NabJet.constantCoeff_DpolyN_eq _ cp u P _ P.support subset_rfl,
      GlobalTheory.PowGerm.NabJet.constantCoeff_DpolyN_eq _ cp u P _ P.support subset_rfl,
      GlobalTheory.PowGerm.NabJet.constantCoeff_DpolyN_eq _ cp u P _ P.support subset_rfl, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun mo _ => ?_)
    rw [add_mul, (hD mo).map_add, _root_.map_add, mul_add]
  · show nabValN B k h w0 m (a • f) cp u P = a • nabValN B k h w0 m f cp u P
    unfold nabValN
    rw [GlobalTheory.PowGerm.NabJet.constantCoeff_DpolyN_eq _ cp u P _ P.support subset_rfl,
      GlobalTheory.PowGerm.NabJet.constantCoeff_DpolyN_eq _ cp u P _ P.support subset_rfl, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun mo _ => ?_)
    rw [smul_mul_assoc, (hD mo).map_smul, MvPowerSeries.smul_eq_C_mul, _root_.map_mul, MvPowerSeries.constantCoeff_C]
    ring
end GlobalTheory.PlaceInt.FormSum
end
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
namespace GlobalTheory.PlaceInt.FormSum
open GlobalTheory.PlaceInt.ShiftPf
private theorem nabValN_C_mul {R : Type} [CommRing R] {d : ℕ} {O : Type} [CommRing O] [StarRing O] (B : FB R d O)
    (k : Type) [CommRing k] [Algebra ℚ k] [Algebra R k] (h : PS k 2 d) (w0 : O) (m : ℕ) {n : ℕ} {Ix : Type} [Fintype Ix]
    (f : PS k n d) (cp : Ix → Fin n) (u : Ix → Fin d → k) (a : k) (P : MvPolynomial Ix k) :
    nabValN B k h w0 m f cp u (MvPolynomial.C a * P) = a * nabValN B k h w0 m f cp u P := by
  have hS : (MvPolynomial.C a * P).support ⊆ P.support := by
    rw [MvPolynomial.C_mul']
    exact MvPolynomial.support_smul
  unfold nabValN
  rw [GlobalTheory.PowGerm.NabJet.constantCoeff_DpolyN_eq _ cp u (MvPolynomial.C a * P) _ P.support hS,
    GlobalTheory.PowGerm.NabJet.constantCoeff_DpolyN_eq _ cp u P _ P.support subset_rfl, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun mo _ => ?_)
  rw [MvPolynomial.coeff_C_mul]
  ring
end GlobalTheory.PlaceInt.FormSum
end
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
namespace GlobalTheory.PlaceInt.FormSum
open GlobalTheory.PlaceInt.ShiftPf
theorem sum_hv_formal_kernel : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) [StarRing (𝓞 E)], (∀ a : 𝓞 E, star a = H.bar a) → ∀ (T : CDVR) (io : c.F →+* T.Fr) (y : IntFr Xo c T io) (C : IntegralChartA3 Xo c T io y), Good3 C → ∀ nab : NabV Xo c, IsNab Xo c nab → ∀ (e : ℕ) (ρ : ℝ) (w : (E →+* ℂ) × ℕ → ℕ) (n : ℕ), 0 < e → ChBound C e ρ w n → ∀ (ℓ : ℕ), ℓ.Prime → ¬ IsUnit (ℓ : T.V) → ∀ (N k M : ℕ) (p q : Matrix (Fin n) (Fin n) (𝓞 E)), Odd N → IsSim H (p * q) (N ^ 2) → N ^ 2 = k * M → Nat.Coprime k ℓ → AllRat Xo (xOf y) M → ∀ (J : Type) [Fintype J] (a : J → Fin n → (ptO Xo (xOf y) ⟶ Xo.univ.t.G)), Function.Injective a → (∀ u : Fin n → (ptO Xo (xOf y) ⟶ Xo.univ.t.G), (∃ i, a i = u) ↔ (Kills Xo (p * q) u ∧ ∀ b, ∃ α, FormPt C (u b) α)) → ∀ (F : Fin n → SecN Xo (xOf y) (N ^ 2)) (G : J → Fin n → SecN Xo (xOf y) (N ^ 2)), (∀ b, Regular C (N ^ 2) (F b)) → (∀ i b, Moves Xo (a i b) (F b) (G i b)) → (∀ i, Kills Xo q (a i) → ∃ r : Fin n → T.V, ∏ b, r b = 1 ∧ ∀ b j, (G i b).f j = liftFun Xo.univ.t.G _ (T := ptO Xo (xOf y)) (toΓ T.Fr (algebraMap T.V T.Fr (r b))) * (F b).f j) → ∀ (P : MvPolynomial (LtN Dw n) c.F) (s : c.F), P ∈ HH c w n → MvPolynomial.map io (MvPolynomial.C s * pushL c ((p * q).map (algebraMap (𝓞 E) E)) P) ∈ FFV (Dw := Dw) T w n → letI := io.toAlgebra; ∃ z : T.Fr, ((-ρ : ℝ) : EReal) ≤ nval T.V e z ∧ io s * ∑ i, hv Xo c nab y.1 (N ^ 2) (G i) P = (Nat.card {i : J // Kills Xo q (a i)} : T.Fr) * io (∏ τ : E →+* ℂ, embK c τ p.det ^ Dw.mult τ) * z := by
  intro E _ _ _ H Dw l Xo c _ hstar T io y C hG nab hnab e ρ w n he hCh ℓ hℓ hℓu N k M p q hN hsim hNk hkℓ hrat J _ a ha
    hiff F G hF hmove hkill P s hP hFF
  let _ := io.toAlgebra
  obtain ⟨B, hB, hBall⟩ := GlobalTheory.T.integralChart_formalBiextension_gauge_bound E H Dw l Xo c hstar T io y C
  obtain ⟨hcan, hg0, heig, hbd⟩ := hBall B hB
  obtain ⟨⟨Θ, hΘ⟩, jo, hjo⟩ := GlobalTheory.T.gauge_thirdDifference_symmetry_integral_exponentials T.V (chD C.ch) (𝓞 E) B T.Fr (gaugeOf C) H.w0 hcan
  have hNpos : N ^ 2 ≠ 0 := pow_ne_zero 2 (Odd.pos hN).ne'
  have hN2 : ((N ^ 2 : ℕ) : 𝓞 E) ≠ 0 := Nat.cast_ne_zero.mpr hNpos

  let sM : Matrix (Fin n) (Fin n) (𝓞 E) := Matrix.of fun j i => star ((p * q) i j)
  have hsimS : ∀ j1 k1, ∑ i, star ((p * q) i j1) * (p * q) i k1 = if j1 = k1 then ((N ^ 2 : ℕ) : 𝓞 E) else 0 := by
    intro j1 k1
    simp only [hstar]
    exact hsim j1 k1
  have hsM : sM * (p * q) = ((N ^ 2 : ℕ) : 𝓞 E) • (1 : Matrix (Fin n) (Fin n) (𝓞 E)) := by
    ext j1 k1
    rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply]
    simp only [sM, Matrix.of_apply]
    rw [hsimS j1 k1]
    split_ifs <;> simp
  obtain ⟨hdet, hsM'⟩ := sim_two_sided sM (p * q) _ hN2 hsM

  have h51 := fun (kk : ℕ) (Fk : SecN Xo (xOf y) kk) => GlobalTheory.T.regular_section_integral_germ_unique_scale E H Dw l Xo c hstar T io y C hG.1 kk Fk
  choose f hf using fun b => (h51 (N ^ 2) (F b)).1 (hF b)
  have hkpq : ∀ i, Kills Xo (p * q) (a i) := fun i => ((hiff (a i)).mp ⟨i, rfl⟩).1
  choose α hα using fun i b => ((hiff (a i)).mp ⟨i, rfl⟩).2 b
  have h66 := GlobalTheory.T.formal_group_points_of_integral_chart_spec E H Dw l Xo c hstar T io y C B hB
  have h67 := fun (mu : Matrix (Fin n) (Fin n) (𝓞 E)) => GlobalTheory.T.kills_formalPoints_iff_mem_coordinateKernel E H Dw l Xo c hstar T io y C B hB n mu
  have hker : ∀ i, α i ∈ kerM B (p * q) := fun i => (h67 (p * q) (a i) (α i) (hα i)).mp (hkpq i)
  have hsm : ∀ i b, Small (α i b) := fun i => by
    obtain ⟨h1, -⟩ := hker i
    exact h1
  have hinj : Function.Injective α := by
    intro i j hij
    apply ha
    funext b
    exact (h66.2.1 (a i b) (a j b) (α i b) (α j b) (hα i b) (hα j b)).mpr (congrFun hij b)
  have hrange : Set.range α = kerM B (p * q) := by
    ext β
    constructor
    · rintro ⟨i, rfl⟩
      exact hker i
    · intro hβ
      have hβs : ∀ b, Small (β b) := by
        obtain ⟨h1, -⟩ := hβ
        exact h1
      choose a' ha' using fun b => h66.2.2.2.2 (β b) (hβs b)
      obtain ⟨i, hi⟩ := (hiff a').mpr ⟨(h67 (p * q) a' β ha').mpr hβ, fun b => ⟨β b, ha' b⟩⟩
      refine ⟨i, funext fun b => ?_⟩
      exact (h66.2.1 (a i b) (a' b) (α i b) (β b) (hα i b) (ha' b)).mp (congrFun hi b)

  have htor : ∀ i b, a i b ^ (N ^ 2) = 1 := fun i b =>
    GlobalTheory.PtTie.IsSymAct.pow_eq_one Xo.univ.t.G Xo.univ.t.PP (hmove i b)
  have h70 := GlobalTheory.T.exists_translateUnit_symmetric_formalGroup_point E H Dw l Xo c hstar T io y C hG.1 B hB Θ jo hΘ hjo (N ^ 2) hN.pow
  choose u hu hgerm using fun i b => h70 (a i b) (α i b) (hα i b) (htor i b)
  obtain ⟨κ, hκ, hκ1⟩ := GlobalTheory.T.exists_integral_exponential_similitude_gauge T.V (chD C.ch) (𝓞 E) B T.Fr (gaugeOf C) H.w0 hcan n (p * q) (N ^ 2) hsimS
  have hU : ∀ i, (∏ b, evV (n := n) ![pt T.V (chD C.ch) b] (u i b)) * shift B.G.F (α i) κ = κ := fun i =>
    GlobalTheory.T.prod_symmetricTranslationUnits_eq_kappa_ratio T.V (chD C.ch) (𝓞 E) B T.Fr (gaugeOf C) H.w0 hcan Θ jo hΘ hjo n (p * q) (N ^ 2) hN.pow hsimS κ hκ
      (α i) (hker i) (u i) (fun b => hu i b)
  have hq : ∀ i, α i ∈ kerM B q → (∏ b, evV (n := n) ![pt T.V (chD C.ch) b] (u i b)) *
      shift B.G.F (α i) (∏ b, evV (n := n) ![pt T.V (chD C.ch) b] (f b)) =
      ∏ b, evV (n := n) ![pt T.V (chD C.ch) b] (f b) := by
    intro i hiq
    obtain ⟨r, hr1, hr⟩ := hkill i ((h67 q (a i) (α i) (hα i)).mpr hiq)
    rw [← box_shift B (hsm i) (u i) f]
    conv_rhs => rw [← box_smul r hr1 f]
    refine Finset.prod_congr rfl (fun b _ => ?_)
    congr 1
    exact (h51 (N ^ 2) (G i b)).2.1 _ _ (hgerm i b (F b) (G i b) (f b) (hF b) (hf b) (hmove i b))
      ((h51 (N ^ 2) (F b)).2.2 (G i b) (r b) (f b) (hr b) (hf b))

  have hFinHt := GlobalTheory.T.finiteHeight_formalGroup_uniformisedModel E H Dw l Xo c hstar T io y C hG B hB
  have hN1 : 1 ≤ N ^ 2 := Nat.one_le_iff_ne_zero.mpr hNpos
  have hM0 : 0 < M := by
    rcases Nat.eq_zero_or_pos M with h0 | h0
    · rw [h0, MulZeroClass.mul_zero] at hNk
      exact absurd hNk hNpos
    · exact h0
  have hsplit : SplitKer B (p * q) := by
    have e0 : sM * (p * q) = ((k * M : ℕ) : 𝓞 E) • (1 : Matrix (Fin n) (Fin n) (𝓞 E)) := by
      rw [← hNk]
      exact hsM
    exact (GlobalTheory.T.splitKernel_formalGroup_of_rational_torsion E H Dw l Xo c hstar T io y C hG B hB ℓ hℓ hℓu n (p * q) sM k M hkℓ hM0 e0 hrat).1
  have hjac : ∀ x : Matrix (Fin n) (Fin n) (𝓞 E), algebraMap T.V T.Fr (jacM B x) =
      ∏ τ : E →+* ℂ, (io.comp (embK c τ)) x.det ^ Dw.mult τ := fun x =>
    GlobalTheory.JacVal.jacM_eq_prod T.V (chD C.ch) (𝓞 E) B T.Fr n x (E →+* ℂ) Dw.mult (fun τ => io.comp (embK c τ))
      C.ch.uvec heig C.ch.chart.basis
  have hdetpq : ∀ τ : E →+* ℂ, io (embK c τ (p * q).det) ≠ 0 := by
    intro τ
    refine (map_ne_zero io).mpr ?_
    intro h0
    have e0 := congrArg Matrix.det hsM
    rw [Matrix.det_mul, Matrix.det_smul, Matrix.det_one, MulOneClass.mul_one] at e0
    have e5 := congrArg (embK c τ) e0
    rw [_root_.map_mul, h0, MulZeroClass.mul_zero, _root_.map_pow, _root_.map_natCast] at e5
    exact (pow_ne_zero _ (Nat.cast_ne_zero.mpr hNpos)) e5.symm
  have hjpq : jacM B (p * q) ≠ 0 := by
    intro h0
    have e0 := hjac (p * q)
    rw [h0, _root_.map_zero] at e0
    exact (Finset.prod_ne_zero_iff.mpr fun τ _ => pow_ne_zero _ (hdetpq τ)) e0.symm
  obtain ⟨g, hg⟩ := sum_twisted B p q (((kerM B q).ncard : T.V) * jacM B p)
    (fun f0 hf0 => GlobalTheory.T.jacobian_nonzero_splitting_of_product T.V (chD C.ch) (𝓞 E) B hFinHt n p q sM (N ^ 2) hN1 hsM hsM' inferInstance hN2 hjpq
      hsplit f0 hf0)
    κ hκ1 α hinj hrange (∏ b, evV (n := n) ![pt T.V (chD C.ch) b] (f b))
    (fun i => ∏ b, evV (n := n) ![pt T.V (chD C.ch) b] (u i b)) hU hq

  have hhv : ∀ i, hv Xo c nab y.1 (N ^ 2) (G i) P = nabValN B T.Fr (gaugeOf C) H.w0 (N ^ 2)
      (FB.toK T.Fr ((∏ b, evV (n := n) ![pt T.V (chD C.ch) b] (u i b)) *
        shift B.G.F (α i) (∏ b, evV (n := n) ![pt T.V (chD C.ch) b] (f b))))
      (fun ℓ : LtN Dw n => ℓ.2.2) (fun ℓ => C.ch.uvec ⟨ℓ.1, ℓ.2.1⟩) (MvPolynomial.map io P) := by
    intro i
    rw [← box_shift B (hsm i) (u i) f]
    exact GlobalTheory.T.harmonicValue_integralPoint_eq_value_on_biextensionCopies E H Dw l Xo c hstar T io y C nab hnab B hB (N ^ 2) n (G i) _
      (fun b => hgerm i b (F b) (G i b) (f b) (hF b) (hf b) (hmove i b)) w P hP
  have hlin := isLinearMap_nabValN B T.Fr (gaugeOf C) H.w0 (N ^ 2) (fun ℓ : LtN Dw n => ℓ.2.2)
    (fun ℓ => C.ch.uvec ⟨ℓ.1, ℓ.2.1⟩) (MvPolynomial.map io P)
  have e1 : ∀ X : J → PS T.V n (chD C.ch), ∑ i, nabValN B T.Fr (gaugeOf C) H.w0 (N ^ 2) (FB.toK T.Fr (X i))
      (fun ℓ : LtN Dw n => ℓ.2.2) (fun ℓ => C.ch.uvec ⟨ℓ.1, ℓ.2.1⟩) (MvPolynomial.map io P) =
      nabValN B T.Fr (gaugeOf C) H.w0 (N ^ 2) (FB.toK T.Fr (∑ i, X i))
      (fun ℓ : LtN Dw n => ℓ.2.2) (fun ℓ => C.ch.uvec ⟨ℓ.1, ℓ.2.1⟩) (MvPolynomial.map io P) := by
    intro X
    have e0 := _root_.map_sum (IsLinearMap.mk' _ hlin) (fun i => FB.toK T.Fr (X i)) Finset.univ
    simp only [IsLinearMap.mk'_apply] at e0
    rw [← e0]
    simp only [FB.toK, _root_.map_sum]
  have e2 : ∀ (t : T.V) (Y : PS T.V n (chD C.ch)), nabValN B T.Fr (gaugeOf C) H.w0 (N ^ 2) (FB.toK T.Fr (t • Y))
      (fun ℓ : LtN Dw n => ℓ.2.2) (fun ℓ => C.ch.uvec ⟨ℓ.1, ℓ.2.1⟩) (MvPolynomial.map io P) =
      algebraMap T.V T.Fr t * nabValN B T.Fr (gaugeOf C) H.w0 (N ^ 2) (FB.toK T.Fr Y)
      (fun ℓ : LtN Dw n => ℓ.2.2) (fun ℓ => C.ch.uvec ⟨ℓ.1, ℓ.2.1⟩) (MvPolynomial.map io P) := by
    intro t Y
    have e0 := hlin.map_smul (algebraMap T.V T.Fr t) (FB.toK T.Fr Y)
    simp only [smul_eq_mul] at e0
    rw [← e0]
    congr 1
    simp only [FB.toK, MvPowerSeries.smul_eq_C_mul, _root_.map_mul, MvPowerSeries.map_C]
  have e3 := GlobalTheory.T.connectionValueLevel_kappa_mul_pullback T.V (chD C.ch) (𝓞 E) B T.Fr (gaugeOf C) H.w0 hg0 n (p * q) (N ^ 2) κ hκ (E →+* ℂ) Dw.mult
    (fun τ => io.comp (embK c τ)) C.ch.uvec heig (MvPolynomial.map io P) g
  have mpush := map_pushL c io (p * q) P
  have hcard : (kerM B q).ncard = Nat.card {i : J // Kills Xo q (a i)} := by
    have hset : kerM B q = α '' {i | Kills Xo q (a i)} := by
      ext β
      constructor
      · intro hβ
        obtain ⟨i, rfl⟩ : β ∈ Set.range α := by
          rw [hrange]
          exact kerM_subset B p q hβ
        exact ⟨i, (h67 q (a i) (α i) (hα i)).mpr hβ, rfl⟩
      · rintro ⟨i, hi, rfl⟩
        exact (h67 q (a i) (α i) (hα i)).mp hi
    rw [hset, Set.ncard_image_of_injective _ hinj]
    exact (Nat.card_coe_set_eq _).symm
  refine ⟨nabValN B T.Fr (gaugeOf C) H.w0 1 (FB.toK T.Fr g) (fun ℓ : LtN Dw n => ℓ.2.2) (fun ℓ => C.ch.uvec ⟨ℓ.1, ℓ.2.1⟩)
      (MvPolynomial.map io (MvPolynomial.C s * pushL c ((p * q).map (algebraMap (𝓞 E) E)) P)),
    hbd e ρ w n hCh 1 _ hFF g, ?_⟩
  rw [Finset.sum_congr rfl (fun i _ => hhv i), e1, hg, e2, e3, ← mpush,
    _root_.map_mul (MvPolynomial.map io), MvPolynomial.map_C, nabValN_C_mul,
    _root_.map_mul (algebraMap T.V T.Fr), _root_.map_natCast (algebraMap T.V T.Fr), hjac p, hcard, _root_.map_prod]
  simp only [_root_.map_pow, RingHom.coe_comp, Function.comp_apply]
  ring
end GlobalTheory.PlaceInt.FormSum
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
theorem solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) [StarRing (𝓞 E)], (∀ a : 𝓞 E, star a = H.bar a) → ∀ (T : CDVR) (io : c.F →+* T.Fr) (y : IntFr Xo c T io) (C : IntegralChartA3 Xo c T io y), Good3 C → ∀ nab : NabV Xo c, IsNab Xo c nab → ∀ (e : ℕ) (ρ : ℝ) (w : (E →+* ℂ) × ℕ → ℕ) (n : ℕ), 0 < e → ChBound C e ρ w n → ∀ (ℓ : ℕ), ℓ.Prime → ¬ IsUnit (ℓ : T.V) → ∀ (N k M : ℕ) (p q : Matrix (Fin n) (Fin n) (𝓞 E)), Odd N → IsSim H (p * q) (N ^ 2) → N ^ 2 = k * M → Nat.Coprime k ℓ → AllRat Xo (xOf y) M → ∀ (J : Type) [Fintype J] (a : J → Fin n → (ptO Xo (xOf y) ⟶ Xo.univ.t.G)), Function.Injective a → (∀ u : Fin n → (ptO Xo (xOf y) ⟶ Xo.univ.t.G), (∃ i, a i = u) ↔ (Kills Xo (p * q) u ∧ ∀ b, ∃ α, FormPt C (u b) α)) → ∀ (F : Fin n → SecN Xo (xOf y) (N ^ 2)) (G : J → Fin n → SecN Xo (xOf y) (N ^ 2)), (∀ b, Regular C (N ^ 2) (F b)) → (∀ i b, Moves Xo (a i b) (F b) (G i b)) → (∀ i, Kills Xo q (a i) → ∃ r : Fin n → T.V, ∏ b, r b = 1 ∧ ∀ b j, (G i b).f j = liftFun Xo.univ.t.G _ (T := ptO Xo (xOf y)) (toΓ T.Fr (algebraMap T.V T.Fr (r b))) * (F b).f j) → ∀ (P : MvPolynomial (LtN Dw n) c.F) (s : c.F), P ∈ HH c w n → MvPolynomial.map io (MvPolynomial.C s * pushL c ((p * q).map (algebraMap (𝓞 E) E)) P) ∈ FFV (Dw := Dw) T w n → letI := io.toAlgebra; ∃ z : T.Fr, ((-ρ : ℝ) : EReal) ≤ nval T.V e z ∧ io s * ∑ i, hv Xo c nab y.1 (N ^ 2) (G i) P = (Nat.card {i : J // Kills Xo q (a i)} : T.Fr) * io (∏ τ : E →+* ℂ, embK c τ p.det ^ Dw.mult τ) * z := by
  first | exact @GlobalTheory.PlaceInt.FormSum.sum_hv_formal_kernel | exact GlobalTheory.PlaceInt.FormSum.sum_hv_formal_kernel | (intros; apply GlobalTheory.PlaceInt.FormSum.sum_hv_formal_kernel <;> assumption)
