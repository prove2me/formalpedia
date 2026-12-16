-- Prove2me | solution 1 for GlobalTheory.RealMult.level_descend
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T12:16:54.218901+00:00
-- url     : https://prove2.me/submissions/55ffd57f-927d-4b46-9caa-e38f72c3f34d

import Mathlib
import Definitions.hex_be.hex_e2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HilbertKodairaSpencer_8676c4eff2219fde
import Definitions.hex_3f.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueDetGen
import Definitions.hex_f2.hex_19.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_FormallyUnramifiedOfTangentMapInjective
import Definitions.hex_93.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCompletionPointClosedPointMemOfSmooth
import Definitions.hex_4b.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_FiniteLocalLifts_SmLift
import Definitions.hex_29.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelStructureDescends
import Theorems.hex_42.hex_fd.Thm_GlobalTheory_RealMult_LevelDescend_push_injective
import Theorems.hex_2e.hex_56.Thm_GlobalTheory_RealMult_LevelDescend_push_surjective
import Theorems.hex_22.hex_b8.Thm_GlobalTheory_RealMult_LevelDescend_push_mul
import Theorems.hex_92.hex_a6.Thm_GlobalTheory_RealMult_LevelDescend_push_one
import Theorems.hex_56.hex_91.Thm_GlobalTheory_RealMult_LevelDescend_push_pow
import Theorems.hex_62.hex_81.Thm_GlobalTheory_RealMult_LevelDescend_push_pt_act
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b3.hex_d9.Thm_GlobalTheory_ChartBaseChange_push_injective
import Theorems.hex_f3.hex_df.Thm_GlobalTheory_ChartBaseChange_push_mul
import Theorems.hex_2f.hex_81.Thm_GlobalTheory_ChartBaseChange_push_one
import Theorems.hex_aa.hex_06.Thm_GlobalTheory_ChartBaseChange_push_surjective
import Theorems.hex_4e.hex_13.Thm_GlobalTheory_ConstGrp_push_injective
import Theorems.hex_dc.hex_98.Thm_GlobalTheory_CoordAdd_push_injective
import Theorems.hex_11.hex_0c.Thm_GlobalTheory_CoverOpCompat_push_mul
import Theorems.hex_14.hex_fc.Thm_GlobalTheory_CoverOpCompat_push_one
import Theorems.hex_9c.hex_75.Thm_GlobalTheory_EndRosati_push_mul
import Theorems.hex_06.hex_30.Thm_GlobalTheory_Ex_OneGen_UnivBasis_inj
import Theorems.hex_8d.hex_46.Thm_GlobalTheory_FormalLog_CZ_pt
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_4e.hex_19.Thm_GlobalTheory_OneBasis_ShortSum_surj
import Theorems.hex_aa.hex_1b.Thm_GlobalTheory_RealMult_LevelPull_push_mul
import Theorems.hex_52.hex_65.Thm_GlobalTheory_RealMult_LevelPull_push_one
import Theorems.hex_55.hex_b5.Thm_GlobalTheory_RealMult_LevelPull_push_pow
import Theorems.hex_d1.hex_a0.Thm_GlobalTheory_SS_Dil_tors
import Theorems.hex_2f.hex_3c.Thm_GlobalTheory_ShapePull_push_mul
import Theorems.hex_61.hex_83.Thm_GlobalTheory_SharpFamRel_push_mul
import Theorems.hex_26.hex_b2.Thm_GlobalTheory_SiegelPull_push_injective
import Theorems.hex_c2.hex_46.Thm_GlobalTheory_SiegelPull_push_surjective
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_a1.hex_30.Thm_GlobalTheory_ZJ_GenericWt_push_surjective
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
import Theorems.hex_74.hex_a5.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux11__5b656cfe231c
import Theorems.hex_41.hex_2a.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux12__47cd1097fb73
import Theorems.hex_77.hex_58.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux1__46bcffb5dcdc
import Theorems.hex_d7.hex_9d.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux2__390a7bbeff16
import Theorems.hex_ef.hex_74.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux3__73b85d5b6fef
import Theorems.hex_5a.hex_a6.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_laurent_T_neg_one_mul_T_one__cb89f582ff5e
import Theorems.hex_bd.hex_a1.Thm_ReciprocityTheory_ChartRestriction_G_Semi_Nb_inj
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.RealMult
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.RealMult
open LevelDescend
namespace GlobalTheory.RealMult
theorem _root_.solution : ∀ {F : Type} [Field F] [NumberField F] {𝔠 : FracId F} {S S₀ : Scheme.{0}}
    {X : Obj F 𝔠 S} {X₀ : Obj F 𝔠 S₀} {b : S₀ ⟶ S} {i : X₀.A.left ⟶ X.A.left}, X₀.IsPullBy X b i →
    (∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] (t : Sp Ω ⟶ S), ∃ t₀ : Sp Ω ⟶ S₀, t₀ ≫ b = t) →
    ∀ {N : ℕ} (α₀ : X₀.Level N) (q : Fin 2 → (𝟙_ (Over S) ⟶ X.A)), (∀ k, q k ^ N = 1) →
    (∀ k, (α₀.pt k).left ≫ i = b ≫ (q k).left) → Nonempty (X.Level N) := by
  intro F _ _ 𝔠 S S₀ X X₀ b i h hfac N α₀ q hq hpq
  refine ⟨{ pt := q, tors := hq, inj := ?_, surj := ?_ }⟩
  · intro Ω _ _ t a c e
    obtain ⟨t₀, rfl⟩ := hfac Ω t
    apply α₀.inj Ω t₀ a c
    apply push_injective h
    rw [push_mul h, push_one h, push_pt_act h α₀ q hpq, push_pt_act h α₀ q hpq]
    exact e
  · intro Ω _ _ t y hy
    obtain ⟨t₀, rfl⟩ := hfac Ω t
    obtain ⟨z, rfl⟩ := push_surjective h (T := Over.mk t₀) y
    have hz : z ^ N = 1 := by
      apply push_injective h
      rw [push_pow h, push_one h]
      exact hy
    obtain ⟨a, c, hac⟩ := α₀.surj Ω t₀ z hz
    refine ⟨a, c, ?_⟩
    rw [hac, push_mul h, push_pt_act h α₀ q hpq, push_pt_act h α₀ q hpq]
end GlobalTheory.RealMult
