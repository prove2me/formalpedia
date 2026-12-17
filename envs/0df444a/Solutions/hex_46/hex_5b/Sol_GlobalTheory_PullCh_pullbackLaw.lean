-- Prove2me | solution 1 for GlobalTheory.PullCh.pullbackLaw
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T14:41:54.578276+00:00
-- url     : https://prove2.me/submissions/43606a4f-480c-4f52-b043-7ad105e7dfd4

import Mathlib
import Definitions.hex_e2.hex_34.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_GenericFiniteMaps
import Definitions.hex_0c.hex_31.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteCohOfForallModification
import Definitions.hex_67.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDualPullback
import Definitions.hex_14.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RiemannRochHomDualAverageStatement
import Definitions.hex_a1.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinitePushforwardEulerCharTwistStatement
import Definitions.hex_20.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PushforwardTwistHomDualIsoStatement
import Definitions.hex_80.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondChernDegreeOfEulerCharStatement
import Definitions.hex_dd.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenRankPushforwardAmpleTwistStatement
import Definitions.hex_87.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectiveSurfacePullbackLaw
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_68.hex_7f.Thm_GlobalTheory_DualPull_exists_dual_pullback
import Theorems.hex_13.hex_66.Thm_GlobalTheory_HermFrame_IsHermFrame_dual
import Theorems.hex_0b.hex_75.Thm_GlobalTheory_LieVB_IsEigenProj_dual
import Theorems.hex_42.hex_98.Thm_GlobalTheory_T_finite_pushforward_euler_char_twist
import Theorems.hex_69.hex_ff.Thm_GlobalTheory_T_gen_rank_pushforward_ample_twist
import Theorems.hex_f8.hex_44.Thm_GlobalTheory_T_pushforward_twist_hom_dual_iso
import Theorems.hex_6b.hex_e7.Thm_GlobalTheory_T_riemann_roch_hom_dual_average
import Theorems.hex_68.hex_53.Thm_GlobalTheory_T_second_chern_degree_of_euler_char
import Theorems.hex_43.hex_8b.Thm_GlobalTheory_VB_ActsThrough_dual
import Theorems.hex_e5.hex_db.Thm_GlobalTheory_VB_IsEquivariant_dual
import Theorems.hex_48.hex_3e.Thm_GlobalTheory_VB_IsVB_isFiniteQC
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback
import Theorems.hex_a1.hex_1a.Thm_GlobalTheory_VB_isVB_structureModule
import Theorems.hex_83.hex_0e.Thm_GlobalTheory_Weight_IsConj_dual
import Theorems.hex_16.hex_58.Thm_GlobalTheory_Weight_IsSmooth_dual
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_fd.hex_e1.Thm_GlobalTheory_isLB_lbPow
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
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_99.hex_b8.Thm_ReciprocityTheory_L2DbarEstimates_I_dual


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
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits Filter
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.LB (toMod)
open GlobalTheory.VB
open GlobalTheory.IndefiniteRowSideFullHecke.GenericFiniteMaps
open GlobalTheory
open GlobalTheory GlobalTheory.PullCh
namespace GlobalTheory.PullCh
theorem _root_.solution : ∀ (k : Type) [Field k] (T : Scheme.{0}) [Algebra k Γ(T, ⊤)] [IsIntegral T],
    IsProjSurface k T → PullbackLaw k T := by
  intro k _ T _ _ hT T' _ _ hT' ρ d hc hd E r hE
  obtain ⟨-, L, hL⟩ := isProper_and_exists_isAmpleLB_of_isProjOver hT'.isProjOver
  obtain ⟨θ, -, -, hθ⟩ := GlobalTheory.DualPull.exists_dual_pullback T T' ρ
  have := hθ E r hE
  have hG := hE.pullback ρ
  have hD := hE.dual.pullback ρ
  refine GlobalTheory.T.second_chern_degree_of_euler_char k T' hT' _ _ r hG ⟨asIso (θ E)⟩ L hL.isLB _ ?_
  have e₁ := GlobalTheory.T.finite_pushforward_euler_char_twist k T T' hT hT' ρ hc L hL _ hG.isFiniteQC
  have e₂ := GlobalTheory.T.finite_pushforward_euler_char_twist k T T' hT hT' ρ hc L hL _ hD.isFiniteQC
  have e₃ := GlobalTheory.T.finite_pushforward_euler_char_twist k T T' hT hT' ρ hc L hL _ (isVB_structureModule T').isFiniteQC
  filter_upwards [e₁, e₂, e₃] with n h₁ h₂ h₃
  have hM := isLB_lbPow hL.isLB n
  obtain ⟨⟨φ₁⟩, ⟨φ₂⟩⟩ := GlobalTheory.T.pushforward_twist_hom_dual_iso T T' ρ E r hE _ hM
  have hA := GlobalTheory.T.riemann_roch_hom_dual_average k T hT E r hE _ h₃.1
  rw [GlobalTheory.T.gen_rank_pushforward_ample_twist k T T' hT hT' ρ hc d hd _ hM] at hA
  rw [← h₁.2, ← h₂.2, ← h₃.2, chi_congr k φ₁, chi_congr k φ₂, hA]
end GlobalTheory.PullCh
