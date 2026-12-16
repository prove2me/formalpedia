-- Prove2me | solution 1 for GlobalTheory.CorankOne.isVB_cokernel_ofGeneric
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T19:55:08.592305+00:00
-- url     : https://prove2.me/submissions/4cf3e5b1-a1b0-4edc-a123-4050b85a15e1

import Mathlib
import Definitions.hex_c1.hex_59.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsFlagModelHermSum
import Definitions.hex_8a.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AppInjectiveOfFrames
import Definitions.hex_92.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ResidueDegreeOfIsOpenImmersion
import Definitions.hex_88.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsFrameOfBijectiveStalk
import Definitions.hex_da.hex_68.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsModelRefinementGenerating
import Definitions.hex_53.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_KrullDimOneOfFiniteGeneric
import Definitions.hex_ef.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverIffIsProperAndExistsIsAmpleLB
import Definitions.hex_b3.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticCurveSubbundleCover
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_16.hex_a5.Thm_GlobalTheory_Adelic_projSys_gen_mem
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_0e.hex_f5.Thm_GlobalTheory_IndefiniteRowSideFullHecke_PeriodMapPresentation_IsPeriodMap_map_smul
import Theorems.hex_d7.hex_5d.Thm_GlobalTheory_InvertIdeal_exists_common_open
import Theorems.hex_b2.hex_c6.Thm_GlobalTheory_IsoDesc_Eqns_ker
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_78.hex_6c.Thm_GlobalTheory_TrueGeo_SmallSec_fnMap_fnOf
import Theorems.hex_46.hex_d8.Thm_GlobalTheory_Twist_app_resM
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_01.hex_51.Thm_GlobalTheory_ZH_TorsionValue_mem_ker
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_0d.hex_b0.Thm_GlobalTheory_ZJ_TestNorm_gen_mem
import Theorems.hex_f2.hex_e1.Thm_P2M_GlobalTheory_VB_Sub_cokernel___app_eq_zero_iff_d25d49db9efb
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
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.CxPts GlobalTheory.VB GlobalTheory.Cartier
open GlobalTheory.TrueGeo.SmallSec (fnMap fnMap_fnOf)
open GlobalTheory.Twist (resM resM_resM resM_self resM_smul app_resM germ_resM)
open GlobalTheory GlobalTheory.CorankOne
namespace GlobalTheory.CorankOne
theorem _root_.solution {Y : Scheme.{0}} [IsIntegral Y] {F : Y.Modules} [F.IsQuasicoherent] {ι : Type}
    [Fintype ι] (φ : genStalk F →ₗ[Y.functionField] Y.functionField)
    (H : ∀ y : Y, ∃ (U : Y.Opens) (hy : y ∈ U) (e : ι → Γ(F, U)) (i : ι), IsFrame e ∧
      φ (F.presheaf.germ U _ (gen_mem hy) (e i)) ≠ 0 ∧ ∀ j, ∃ g, RegAt y g ∧
        g * φ (F.presheaf.germ U _ (gen_mem hy) (e i)) = φ (F.presheaf.germ U _ (gen_mem hy) (e j))) :
    IsVB (cokernel (Sub.ofGeneric (LinearMap.ker φ)).incl) 1 := by
  intro y
  obtain ⟨U, hy, e, i, he, hi, hg⟩ := H y
  choose g hg hg' using hg
  obtain ⟨W, hW, c⟩ := InvertIdeal.exists_common_open hg
  choose c hc using c
  let N := Sub.ofGeneric (LinearMap.ker φ)
  let π := cokernel.π N.incl
  refine ⟨U ⊓ W, fun _ => π.app _ (resM F inf_le_left (e i)), ⟨hy, hW⟩,
    isFrame_of_forall_exists fun V hV x hx => ?_⟩
  obtain ⟨T, hT, hxT, hle⟩ := QCoh.exists_affine_mem_le x hx
  have hTU : T ≤ U := (hle.trans hV).trans inf_le_left
  have hTW : T ≤ W := (hle.trans hV).trans inf_le_right
  have lc (a : Fin 1 → Γ(Y, T)) : Fintype.linearCombination Γ(Y, T)
      (fun _ : Fin 1 => resM (cokernel N.incl) (hle.trans hV) (π.app _ (resM F inf_le_left (e i)))) a =
      π.app T (a 0 • resM F hTU (e i)) := by
    rw [Fintype.linearCombination_apply, Fin.sum_univ_one, ← app_resM, resM_resM, Scheme.Modules.Hom.app_smul]
  have val (a : Γ(Y, T)) (j : ι) : φ (F.presheaf.germ T _ (gen_mem hxT) (a • resM F hTU (e j))) =
      fnOf T (gen_mem hxT) a * φ (F.presheaf.germ U _ (gen_mem hy) (e j)) := by
    rw [QCoh.germ_smul, germ_resM]
    exact φ.map_smul _ _
  refine ⟨T, hle, hxT, (injective_iff_map_eq_zero _).2 fun a ha => ?_, fun s => ?_⟩
  · rw [lc, N.cokernel_π_app_eq_zero_iff] at ha
    have h0 := (val _ _).symm.trans (ha (gen_mem hxT))
    funext l
    obtain rfl : l = 0 := Subsingleton.elim _ _
    exact fnOf_injective T (gen_mem hxT) (((mul_eq_zero.1 h0).resolve_right hi).trans (map_zero _).symm)
  · obtain ⟨t, rfl⟩ := QCoh.surjective_app_of_epi π hT s
    obtain ⟨a, rfl⟩ := (he T hTU).2 t
    refine ⟨fun _ => ∑ j, a j * resG Y hTW (c j), ?_⟩
    rw [lc, ← sub_eq_zero, ← map_sub, N.cokernel_π_app_eq_zero_iff]
    intro hη
    rw [LinearMap.mem_ker, map_sub, map_sub, val, Fintype.linearCombination_apply, map_sum, map_sum, map_sum,
      Finset.sum_mul, sub_eq_zero]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [val, map_mul, fnOf_resG, hc, mul_assoc, hg']
end GlobalTheory.CorankOne
