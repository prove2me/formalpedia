-- Prove2me | solution 1 for GlobalTheory.KSAgree.der_compat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-18T03:00:59.2627+00:00
-- url     : https://prove2.me/submissions/a11cb9c2-e9c4-4329-9dd1-75f2dd81bb41

import Mathlib
import Definitions.hex_b6.hex_da.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasDefect
import Definitions.hex_2d.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RigidForFan
import Definitions.hex_12.hex_d1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ToroidalCompactificationBis_b38c45fba9756034
import Definitions.hex_ce.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLogDerivationExtensionBasicOpen
import Definitions.hex_4a.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KodairaSpencerConditionRestrictBasicOpenOfAffine
import Definitions.hex_bf.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigidChartDualNumberDeformationStatement
import Definitions.hex_c3.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentBasisExtendsToAffineOpenStatement
import Definitions.hex_ed.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentCoefficientsUniqueAffineOpenStatement
import Definitions.hex_ce.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DerCompat
import Theorems.hex_72.hex_2b.Thm_GlobalTheory_KSAgree_res_res
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_58.hex_6b.Thm_Formalism_L2_Pj_FrCov_Rl_map
import Theorems.hex_6b.hex_5c.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_res_res
import Theorems.hex_c2.hex_94.Thm_GlobalTheory_Algebraise_res_res
import Theorems.hex_2a.hex_5b.Thm_GlobalTheory_AmpleNear_res_res
import Theorems.hex_35.hex_9f.Thm_GlobalTheory_AmpleSpan_IsRatio_basicOpen
import Theorems.hex_34.hex_43.Thm_GlobalTheory_ArcPointDescent_exists_frac
import Theorems.hex_1d.hex_13.Thm_GlobalTheory_CompHt_FormalChar_LimOf_map
import Theorems.hex_d8.hex_aa.Thm_GlobalTheory_ConstThickening_res_res
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_e6.hex_52.Thm_GlobalTheory_EpsCocycle_res_res
import Theorems.hex_84.hex_43.Thm_GlobalTheory_FinAffineCharts_res_res
import Theorems.hex_d0.hex_83.Thm_GlobalTheory_FlagEmb_LeftInv_map
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_3f.hex_21.Thm_GlobalTheory_GenScheme_res_res
import Theorems.hex_b2.hex_5e.Thm_GlobalTheory_HTMap_Val_map
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_cd.hex_46.Thm_GlobalTheory_IsInvariantSection_basicOpen_le
import Theorems.hex_4c.hex_e7.Thm_GlobalTheory_KS_Exist_res_res
import Theorems.hex_19.hex_89.Thm_GlobalTheory_KS_GlueDer_res_res
import Theorems.hex_8b.hex_67.Thm_GlobalTheory_KeyRoot_IsValAt_map
import Theorems.hex_c2.hex_f3.Thm_GlobalTheory_KeyRoot_IsVal_map
import Theorems.hex_05.hex_e9.Thm_GlobalTheory_LocDerExt_res_res
import Theorems.hex_3e.hex_c8.Thm_GlobalTheory_LogKSLoc_exists_frac
import Theorems.hex_68.hex_55.Thm_GlobalTheory_LogKSLoc_leibniz_frac
import Theorems.hex_86.hex_da.Thm_GlobalTheory_PrimeSection_res_res
import Theorems.hex_5d.hex_37.Thm_GlobalTheory_PsiAbelian_exists_frac
import Theorems.hex_6d.hex_be.Thm_GlobalTheory_PsiScalIn_key
import Theorems.hex_ba.hex_43.Thm_GlobalTheory_PushInv_exists_frac
import Theorems.hex_95.hex_b0.Thm_GlobalTheory_QCoh_res_res
import Theorems.hex_47.hex_d2.Thm_GlobalTheory_SS_HtForm_res_res
import Theorems.hex_ac.hex_71.Thm_GlobalTheory_SW_TransComp_key
import Theorems.hex_ed.hex_35.Thm_GlobalTheory_SameZeroScheme_res_res
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_c2.hex_0a.Thm_GlobalTheory_SqZero_res_res
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_7d.hex_32.Thm_GlobalTheory_VolFin_exists_frac
import Theorems.hex_55.hex_be.Thm_GlobalTheory_ZH_GlueTheta_res_res
import Theorems.hex_82.hex_b2.Thm_GlobalTheory_ZJ_TestNorm_exists_frac
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99
import Theorems.hex_92.hex_2d.Thm_P2M_GlobalTheory_exists_baseChange_injective_of_dense__4624a04d1828
import Theorems.hex_84.hex_07.Thm_P2M_GlobalTheory_exists_baseChange_surjective_of_dense__a932f7bbd364
import Theorems.hex_ee.hex_18.Thm_P2M_GlobalTheory_exists_etale_lift_of_etale__a24e3223580a
import Theorems.hex_25.hex_b4.Thm_P2M_GlobalTheory_exists_etale_lift_of_isSeparable__dcb8f7dde308
import Theorems.hex_b7.hex_f0.Thm_P2M_GlobalTheory_exists_free_tensor_of_isUnit__5f2cbf569555
import Theorems.hex_64.hex_cf.Thm_P2M_GlobalTheory_exists_pow_smul_mem_range_of_surjective_baseChange__8fa7102229f8
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_53.hex_30.Thm_P2M_GlobalTheory_generic_freeness__a4725f454720
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_6d.hex_36.Thm_P2M_ReciprocityTheory_L2DbarEstimates_Y_grow__0127ce8a0150
import Theorems.hex_33.hex_45.Thm_P2M_UpperTheory_Reformulated_B_CommonMajorizingLattice_majLattice_common__06b6d465f20d
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_e7.hex_d0.Thm_P2M_UpperTheory_Reformulated_B_Qe3b_measurePreserving_swapPi__572dad87e320
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_74.hex_a5.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux11__5b656cfe231c
import Theorems.hex_41.hex_2a.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux12__47cd1097fb73
import Theorems.hex_77.hex_58.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux1__46bcffb5dcdc
import Theorems.hex_d7.hex_9d.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux2__390a7bbeff16
import Theorems.hex_ef.hex_74.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux3__73b85d5b6fef
import Theorems.hex_5a.hex_a6.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_laurent_T_neg_one_mul_T_one__cb89f582ff5e
import Theorems.hex_a6.hex_b6.Thm_ReciprocityTheory_ChartRestriction_G_Chart_res_res
import Theorems.hex_45.hex_be.Thm_ReciprocityTheory_ChartRestriction_G_FD_BlockIdentityExpansion_key
import Theorems.hex_c7.hex_75.Thm_ReciprocityTheory_ChartRestriction_G_H1_LocalResidues_exists_frac
import Theorems.hex_80.hex_bb.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimC_key
import Theorems.hex_e6.hex_d8.Thm_ReciprocityTheory_ChartRestriction_G_Out_GtBCPf_GluingInclusion_res_res
import Theorems.hex_d3.hex_9a.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_res_res


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField IsLocalRing
open scoped CategoryTheory.Obj Matrix TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.PullbackSections (TanM tv)
open GlobalTheory.KS (rsT pbT C1 IsCoc IsCob)
open GlobalTheory.LogKS (IsField)
open GlobalTheory.RayEv (Ray)
open GlobalTheory.Toroidal GlobalTheory.LogKS GlobalTheory.RigChart GlobalTheory.Heat
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.KSAgree
namespace GlobalTheory.KSAgree
theorem _root_.solution {X : Scheme.{0}} (U : X.affineOpens) (f : Γ(X, U.1)) (P : X.Opens)
    (hP : P ≤ X.basicOpen f) (hPU : P ≤ U.1) (D : Derivation ℤ Γ(X, U.1) Γ(X, U.1))
    (DW : Derivation ℤ Γ(X, X.basicOpen f) Γ(X, X.basicOpen f)) (DP : Derivation ℤ Γ(X, P) Γ(X, P))
    (hW : ∀ r, DW ((X.presheaf.map (homOfLE (X.basicOpen_le f)).op).hom r) =
      (X.presheaf.map (homOfLE (X.basicOpen_le f)).op).hom (D r))
    (hD : ∀ r, DP ((X.presheaf.map (homOfLE hPU).op).hom r) = (X.presheaf.map (homOfLE hPU).op).hom (D r)) :
    ∀ r, DP ((X.presheaf.map (homOfLE hP).op).hom r) = (X.presheaf.map (homOfLE hP).op).hom (DW r) := by
  intro r
  obtain ⟨u, r', hu, hb⟩ := GlobalTheory.LogKSLoc.exists_frac U (X.affineBasicOpen f) (X.basicOpen_le f) f rfl r
  have key : ∀ x : Γ(X, U.1), DP ((X.presheaf.map (homOfLE hP).op).hom
      ((X.presheaf.map (homOfLE (X.basicOpen_le f)).op).hom x)) =
      (X.presheaf.map (homOfLE hP).op).hom (DW ((X.presheaf.map (homOfLE (X.basicOpen_le f)).op).hom x)) := by
    intro x
    rw [res_res _ _ hPU, hD, hW, res_res _ _ hPU]
  exact GlobalTheory.LogKSLoc.leibniz_frac _ DP (fun x y => by rw [DP.leibniz, smul_eq_mul, smul_eq_mul]) DW hu hb
    (key u) (key r')
end GlobalTheory.KSAgree
