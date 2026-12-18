-- Prove2me | solution 1 for GlobalTheory.LocFreeProj.exists_frame
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-18T00:58:57.643502+00:00
-- url     : https://prove2.me/submissions/44326970-608d-4ab1-b27c-596a2e9550f9

import Mathlib
import Definitions.hex_a5.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPreChain
import Definitions.hex_1c.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIsoRestrictPushforwardUnit
import Definitions.hex_98.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmulHomEqZeroOfCover
import Theorems.hex_15.hex_74.Thm_GlobalTheory_LocFreeProj_projective_of_quot
import Theorems.hex_58.hex_6b.Thm_Formalism_L2_Pj_FrCov_Rl_map
import Theorems.hex_d7.hex_42.Thm_GlobalTheory_AddLaw_Represents_equiv
import Theorems.hex_34.hex_af.Thm_GlobalTheory_AddLaw_Represents_of_equiv
import Theorems.hex_21.hex_df.Thm_GlobalTheory_ArcTransport_IsTransport_equiv
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_79.hex_75.Thm_GlobalTheory_FlagBundle_Mat_map_mul
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_b4.hex_81.Thm_GlobalTheory_LocFreeQuot_appTop_idl
import Theorems.hex_4a.hex_e9.Thm_GlobalTheory_MatchRigid_IsTransport_equiv
import Theorems.hex_cb.hex_59.Thm_GlobalTheory_MulSplit_IsG_equiv
import Theorems.hex_af.hex_65.Thm_GlobalTheory_PolFan_IsPolFanOn_of_equiv
import Theorems.hex_67.hex_4e.Thm_GlobalTheory_QCoh_finite_sections_pullback
import Theorems.hex_b1.hex_8a.Thm_GlobalTheory_QCoh_isBaseChange_pullbackSections
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_c2.hex_25.Thm_GlobalTheory_ShFam_Pad_HTBound_Rep_map_mul
import Theorems.hex_5d.hex_b4.Thm_GlobalTheory_Specialise_Specializes_change
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_25.hex_ee.Thm_GlobalTheory_TauTwist_QkRel_equiv
import Theorems.hex_2a.hex_07.Thm_GlobalTheory_TorsorUnit_IsTorsorOn_of_equiv
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback
import Theorems.hex_81.hex_74.Thm_GlobalTheory_VB_Summand_exists_frame_of_projective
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


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry IsLocalRing TopologicalSpace
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.QCoh GlobalTheory.Vert GlobalTheory.MixedLocalChains GlobalTheory.ChainPts GlobalTheory.LocFreeQuot
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.LocFreeProj
variable {X : Scheme.{0}}
namespace GlobalTheory.LocFreeProj
theorem _root_.solution (F : X.Modules) [F.IsQuasicoherent] (g : Γ(X, ⊤)) {U : X.Opens} (hU : IsAffineOpen U)
    [Module.Finite Γ(X, U) Γ(F, U)]
    [Module.Projective (Γ(X, U) ⧸ Ideal.span {resG X (le_top : U ≤ ⊤) g})
      ((Γ(X, U) ⧸ Ideal.span {resG X (le_top : U ≤ ⊤) g}) ⊗[Γ(X, U)] Γ(F, U))]
    (z : (idl g).subscheme) (hz : (idl g).subschemeι z ∈ U) :
    ∃ (W : (idl g).subscheme.Opens) (n : ℕ) (e : Fin n → Γ((Scheme.Modules.pullback (idl g).subschemeι).obj F, W)),
      z ∈ W ∧ VB.IsFrame e := by
  let ι := (idl g).subschemeι
  have e : ι ⁻¹ᵁ U ≤ ι ⁻¹ᵁ U := le_rfl
  have hW : IsAffineOpen (ι ⁻¹ᵁ U) := hU.preimage ι
  letI := appLEAlgebra ι e
  letI := appLEModule ι ((Scheme.Modules.pullback ι).obj F) e
  haveI := appLE_isScalarTower ι ((Scheme.Modules.pullback ι).obj F) e
  have hb := isBaseChange_pullbackSections ι F hW hU e
  haveI := finite_sections_pullback ι F hW hU e
  have h0 : ι.appLE U _ e (resG X (le_top : U ≤ ⊤) g) = 0 := by
    have e₀ : ι.appLE U _ e (resG X (le_top : U ≤ ⊤) g) = restrictGlobal _ (ι ⁻¹ᵁ U) (ι.appTop g) := by
      change (X.presheaf.map _ ≫ ι.appLE U _ e) g = (ι.appTop ≫ (idl g).subscheme.presheaf.map _) g
      rw [Scheme.Hom.map_appLE]
      rfl
    rw [e₀, appTop_idl, map_zero]
  haveI := projective_of_quot (B := Γ((idl g).subscheme, ι ⁻¹ᵁ U)) (M := Γ(F, U))
    (Ideal.span {resG X (le_top : U ≤ ⊤) g}) fun a ha => by
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 ha
      rw [map_mul]
      exact mul_eq_zero_of_right _ h0
  haveI := Module.Projective.of_equiv hb.equiv
  exact VB.Summand.exists_frame_of_projective (G := (Scheme.Modules.pullback ι).obj F) hW ⟨z, hz⟩
end GlobalTheory.LocFreeProj
