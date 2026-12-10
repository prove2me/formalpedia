-- Prove2me | solution 1 for GlobalTheory.AffinePairingGlue.bijective_toDual_app
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-10T15:19:56.883091+00:00
-- url     : https://prove2.me/submissions/86d51162-9a4c-4fcb-b3b8-37e736e26643

import Mathlib
import Definitions.hex_57.hex_6a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PoincareDeRhamDuality_77844eca5689d026
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_a1.hex_0c.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ZeroSectionBase
import Definitions.hex_22.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsDeRhamSheaf
import Definitions.hex_ec.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsDeRhamSheafIff
import Definitions.hex_9a.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsoDualOfAffinePairing
import Theorems.hex_5f.hex_d7.Thm_GlobalTheory_AffinePairingGlue_dualApp_toDual_affine
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_9f.hex_c0.Thm_GlobalTheory_Cartier_resG_self
import Theorems.hex_a9.hex_ff.Thm_GlobalTheory_FlagMod_resG_resG
import Theorems.hex_9a.hex_99.Thm_GlobalTheory_Frames_Glue_dual_ext
import Theorems.hex_61.hex_76.Thm_GlobalTheory_FullPoint_IsFibre_ext
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_d2.hex_ed.Thm_GlobalTheory_KS_VertReg_resG_resG
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_f6.hex_3f.Thm_GlobalTheory_RelChart_dual_ext
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_6c.hex_1e.Thm_GlobalTheory_SqZero_dual_ext
import Theorems.hex_50.hex_e1.Thm_GlobalTheory_TanBasisLocal_dual_ext
import Theorems.hex_46.hex_d8.Thm_GlobalTheory_Twist_app_resM
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_58.hex_00.Thm_GlobalTheory_resG_resG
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
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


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
open CategoryTheory AlgebraicGeometry TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.LB (resG_resG resG_self homOfLinear fun_ext_of_cover exists_fun_of_cover)
open GlobalTheory.Twist (resM resM_resM resM_self resM_smul app_resM)
open GlobalTheory.VB
open GlobalTheory GlobalTheory.AffinePairingGlue
variable {T : Scheme.{0}} {H : T.Modules}
variable (b : ∀ (V : T.Opens), IsAffineOpen V → (Γ(H, V) →ₗ[Γ(T, V)] Γ(H, V) →ₗ[Γ(T, V)] Γ(T, V)))
  (hb : ∀ (V V' : T.Opens) (hV : IsAffineOpen V) (hV' : IsAffineOpen V') (h : V' ≤ V)
    (s t : Γ(H, V)), b V' hV' (resM H h s) (resM H h t) = resG T h (b V hV s t))
namespace GlobalTheory.AffinePairingGlue
theorem _root_.solution {r : ℕ} {U V : T.Opens} {e : Fin r → Γ(H, U)} (he : IsFrame e)
    (h : V ≤ U) (hV : IsAffineOpen V) (hp : (b V hV).IsPerfPair) :
    Function.Bijective ((toDual b hb).app V) := by
  refine ⟨fun s s' hs => hp.bijective_left.1 (LinearMap.ext fun t => ?_), fun l => ?_⟩
  · rw [← dualApp_toDual_affine b hb hV, ← dualApp_toDual_affine b hb hV, hs]
  · obtain ⟨s, hs⟩ := hp.bijective_left.2 (dualApp l le_rfl)
    exact ⟨s, he.dual_ext h fun i => by rw [dualApp_toDual_affine b hb hV, hs]⟩
end GlobalTheory.AffinePairingGlue
