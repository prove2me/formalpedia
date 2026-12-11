-- Prove2me | solution 1 for GlobalTheory.HodgeSub.corr_add_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-10T20:58:38.859585+00:00
-- url     : https://prove2.me/submissions/17c7e9cb-70e7-4410-8219-630f9f2ad2d5

import Mathlib
import Definitions.hex_24.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeIntoDeRhamInjectiveImports
import Definitions.hex_af.hex_60.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExactAndSurjectiveAppOfExactOfEpi
import Definitions.hex_12.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeCorrespondenceLinear
import Theorems.hex_93.hex_f4.Thm_GlobalTheory_HodgeSub_gammaSpecIso_fromSpec_appLE
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_ec.hex_c8.Thm_GlobalTheory_Degen_FormOnto_Rel_form
import Theorems.hex_4a.hex_60.Thm_GlobalTheory_Degen_FormalEmb_Rel_form
import Theorems.hex_79.hex_75.Thm_GlobalTheory_FlagBundle_Mat_map_mul
import Theorems.hex_64.hex_c5.Thm_GlobalTheory_FormCorr_Rel_form
import Theorems.hex_0e.hex_f5.Thm_GlobalTheory_IndefiniteRowSideFullHecke_PeriodMapPresentation_IsPeriodMap_map_smul
import Theorems.hex_6d.hex_be.Thm_GlobalTheory_PsiScalIn_key
import Theorems.hex_7e.hex_c0.Thm_GlobalTheory_QCoh_pullbackSections_smul
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_b0.hex_21.Thm_GlobalTheory_Unif_PolyStep_Rel_form
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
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
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.DeRham GlobalTheory.DeRhamSheaf GlobalTheory.LieVB
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HodgeSub
namespace GlobalTheory.HodgeSub
theorem _root_.solution : ∀ {T : Scheme.{0}} (A : Over T) [GrpObj A] (V : T.Opens) (hV : IsAffineOpen V)
    (s s' : Γ(GlobalTheory.IndefiniteRowSideFullHecke.ZeroSectionBase.hodge A, V)) (c c' : primDR (onAff A hV)) (r : Γ(T, V)),
    GlobalTheory.HodgeSub.Corr A hV s c → GlobalTheory.HodgeSub.Corr A hV s' c' →
      GlobalTheory.HodgeSub.Corr A hV (s + s') (c + c') ∧ GlobalTheory.HodgeSub.Corr A hV (r • s) (r • c) := by
  intro T A _ V hV s s' c c' r hs hs'
  refine ⟨fun v h hv w we => ?_, fun v h hv w we => ?_⟩
  · rw [map_add, hs v h hv w we, hs' v h hv w we, map_add]
    have key : ∀ (a b : Γ((Scheme.Modules.pullback hV.fromSpec).obj (GlobalTheory.IndefiniteRowSideFullHecke.ZeroSectionBase.hodge A), ⊤)),
        (GlobalTheory.TanFibre.form w we).app ⊤ (a + b) = (GlobalTheory.TanFibre.form w we).app ⊤ a + (GlobalTheory.TanFibre.form w we).app ⊤ b :=
      fun a b => map_add _ a b
    have key2 : ∀ (y z : Γ(structureModule (Sp Γ(T, V)), ⊤)),
        (Scheme.ΓSpecIso (CommRingCat.of Γ(T, V))).hom (y + z) =
          (Scheme.ΓSpecIso (CommRingCat.of Γ(T, V))).hom y + (Scheme.ΓSpecIso (CommRingCat.of Γ(T, V))).hom z :=
      fun y z => map_add _ y z
    rw [key, key2]
  · rw [map_smul, hs v h hv w we, GlobalTheory.QCoh.pullbackSections_smul]
    have key : ∀ (a : Γ(Sp Γ(T, V), ⊤)) (x : Γ((Scheme.Modules.pullback hV.fromSpec).obj (GlobalTheory.IndefiniteRowSideFullHecke.ZeroSectionBase.hodge A), ⊤)),
        (GlobalTheory.TanFibre.form w we).app ⊤ (a • x) = a • (GlobalTheory.TanFibre.form w we).app ⊤ x :=
      fun a x => Scheme.Modules.Hom.app_smul _ a x
    have key2 : ∀ (a : Γ(Sp Γ(T, V), ⊤)) (y : Γ(structureModule (Sp Γ(T, V)), ⊤)),
        (Scheme.ΓSpecIso (CommRingCat.of Γ(T, V))).hom (a • y) =
          (Scheme.ΓSpecIso (CommRingCat.of Γ(T, V))).hom a * (Scheme.ΓSpecIso (CommRingCat.of Γ(T, V))).hom y :=
      fun a y => map_mul _ a y
    rw [key, key2, gammaSpecIso_fromSpec_appLE, smul_eq_mul]
end GlobalTheory.HodgeSub
