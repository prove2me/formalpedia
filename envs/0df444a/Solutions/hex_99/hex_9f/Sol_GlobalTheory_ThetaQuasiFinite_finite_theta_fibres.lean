-- Prove2me | solution 1 for GlobalTheory.ThetaQuasiFinite.finite_theta_fibres
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T21:43:23.850465+00:00
-- url     : https://prove2.me/submissions/a0c63fcf-bdfd-40e5-98cd-6da8c7b31eca

import Mathlib
import Definitions.hex_3f.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SRelOneOneIff
import Definitions.hex_64.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_ExistsArBaseAway
import Definitions.hex_5b.hex_d7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__SiegelToroidalIntegral_e42d91fa8fb07a06
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_ad.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_FiniteFibrePoints
import Definitions.hex_d4.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelObjectPullbackLevelPowerCalculus
import Definitions.hex_18.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsThetaLevelAbelianSchemePullback
import Definitions.hex_01.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_HasThetaConstantsIffOfThetaLevelPullback
import Definitions.hex_ef.hex_69.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsMonHomLift
import Definitions.hex_d0.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SiegelPullbackIffEighthPowerPullback
import Definitions.hex_ea.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_EighthPowerShapeDependsOnlyOnMatrices
import Definitions.hex_8d.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaPointDeterminesShapeComplex
import Definitions.hex_ef.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_BijectiveTensorOmegaStd
import Definitions.hex_1d.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinitePointsCycAway
import Theorems.hex_3c.hex_f0.Thm_GlobalTheory_ThetaQuasiFinite_finite_points_cycAway
import Theorems.hex_50.hex_ec.Thm_GlobalTheory_ThetaQuasiFinite_finite_esymm_eq
import Theorems.hex_2d.hex_7c.Thm_GlobalTheory_ThetaQuasiFinite_finite_of_hasTh
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_bd.hex_10.Thm_GlobalTheory_Frames_Model_FrChg_isUnit
import Theorems.hex_d0.hex_ed.Thm_GlobalTheory_Inertia_map_congr
import Theorems.hex_c9.hex_e8.Thm_GlobalTheory_IsSymplecticBasisOfType_isUnit
import Theorems.hex_0d.hex_d8.Thm_GlobalTheory_PerfectPairing_Val_isUnit
import Theorems.hex_d9.hex_02.Thm_GlobalTheory_Points_PtsOver_map_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_65.hex_46.Thm_GlobalTheory_UT_SmallPoint_Ev_mul_pow
import Theorems.hex_59.hex_51.Thm_GlobalTheory_ZH_GlobalGen_IsSec_mul_pow
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_da.hex_b1.Thm_GlobalTheory_ZM_TObj_HasTh_unit_smul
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
import Theorems.hex_e4.hex_61.Thm_ReciprocityTheory_ChartRestriction_G_Out_InhTate_map_map
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_fb.hex_fe.Thm_Reformulated_AutPerF_AcrisZero_map_map
import Theorems.hex_80.hex_66.Thm_Reformulated_AutPerF_Acris_map_map
import Theorems.hex_05.hex_9b.Thm_Reformulated_AutPerF_AinfInv_map_map
import Theorems.hex_8e.hex_96.Thm_Reformulated_AutPerF_Ainf_map_map
import Theorems.hex_0e.hex_c4.Thm_Reformulated_AutPerF_BcrisPlus_map_map
import Theorems.hex_2f.hex_a6.Thm_Reformulated_AutPerF_Bcris_map_congr
import Theorems.hex_79.hex_f6.Thm_Reformulated_AutPerF_Bcris_map_map
import Theorems.hex_fb.hex_8f.Thm_Reformulated_AutPerF_BdR_map_map
import Theorems.hex_ca.hex_5f.Thm_Reformulated_AutPerF_Bst_map_congr
import Theorems.hex_93.hex_55.Thm_Reformulated_AutPerF_Bst_map_map
import Theorems.hex_3c.hex_9b.Thm_Reformulated_AutPerF_PFlat_map_map
import Theorems.hex_82.hex_bd.Thm_Reformulated_AutPerF_Tilt_map_map
import Theorems.hex_d8.hex_d6.Thm_Reformulated_AutPerF_tateModule_map_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
open GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.SiegLev
noncomputable section
open GlobalTheory GlobalTheory.ThetaQuasiFinite
namespace GlobalTheory.ThetaQuasiFinite
theorem _root_.solution : ∀ (h ℓ : ℕ), ℓ.Prime → Odd ℓ → ∀ (W : Matrix (Fin 8) (Fin 8) ℤ) (bas : (Fin (2 * (8 * h)) → ℤ) ≃ₗ[ℤ] (Fin 8 → (Fin h ⊕ Fin h → ℤ))), IsE8 W → ∃ j₀ : ℕ, ∀ j ≥ j₀, ∀ (n n' : ℕ), n ≠ 0 → n' ≠ 0 → ∀ (F : SFam h n (zetaAway n)) (b : TBase (cycAway n') ((ℓ ^ j) ^ 2)) (S : Scheme.{0}) (s : S ⟶ Sp (cycAway n')) (q : S ⟶ F.X) (c : SiegPre h ((ℓ ^ j) ^ 2) (b.ζ : cycAway n') s) (J : Type) (a : J → Matrix (Fin 8) (Fin 8) ℤ) (t : TObj (8 * h) ((ℓ ^ j) ^ 2) J b s), SRel c F.univ 0 0 q → IsSharp W a bas t c → ∀ (K : Type) [Field K] [IsAlgClosed K], (∀ v : Ix (8 * h) ((ℓ ^ j) ^ 2) → K, Set.Finite {y : Sp K ⟶ F.X | ∃ y' : Sp K ⟶ S, y' ≫ q = y ∧ t.HasTh y' v}) ∧ ∀ [Fintype (Ix (8 * h) ((ℓ ^ j) ^ 2))] (M N : ℕ), 1 ≤ M → 1 ≤ N → (∀ i : Fin (Fintype.card (Ix (8 * h) ((ℓ ^ j) ^ 2))), ((i : ℕ) + 1) * M ∣ N) → ∀ E : Fin (Fintype.card (Ix (8 * h) ((ℓ ^ j) ^ 2))) → K, Set.Finite {y : Sp K ⟶ F.X | ∃ (y' : Sp K ⟶ S) (v : Ix (8 * h) ((ℓ ^ j) ^ 2) → K) (u : K), u ≠ 0 ∧ y' ≫ q = y ∧ t.HasTh y' v ∧ ∀ i, E i = u * ((Finset.univ.val.map (fun x => v x ^ M)).esymm ((i : ℕ) + 1)) ^ (N / (((i : ℕ) + 1) * M))} := by
  intro h ℓ hℓ ho W bas hW
  obtain ⟨j₀, H⟩ := finite_of_hasTh h (8 * h) ℓ hℓ ho bas hW
  refine ⟨j₀, fun j hj n n' hn hn' F b S s q c J a t hq ht K _ _ => ?_⟩
  have first : ∀ v : Ix (8 * h) ((ℓ ^ j) ^ 2) → K,
      Set.Finite {y : Sp K ⟶ F.X | ∃ y' : Sp K ⟶ S, y' ≫ q = y ∧ t.HasTh y' v} := fun v => by
    have := finite_points_cycAway hn K
    have := finite_points_cycAway hn' K
    refine (Set.finite_iUnion fun x₀ => Set.finite_iUnion fun s₀ =>
      H j hj n (Nat.pos_of_ne_zero hn) _ _ _ F b S s q c J a t hq ht K x₀ s₀ v).subset ?_
    rintro y ⟨y', e, hv⟩
    exact Set.mem_iUnion.2 ⟨_, Set.mem_iUnion.2 ⟨_, rfl, y', rfl, e, hv⟩⟩
  refine ⟨first, fun M N hM hN hd E => ?_⟩
  refine ((finite_esymm_eq hM (fun i => N / (((i : ℕ) + 1) * M))
    (fun i => Nat.div_pos (Nat.le_of_dvd hN (hd i)) (Nat.mul_pos (Nat.succ_pos _) hM)) E).biUnion
      fun v _ => first v).subset ?_
  rintro y ⟨y', v, u, hu, e, hv, hE⟩
  obtain ⟨r, rfl⟩ := IsAlgClosed.exists_pow_nat_eq u hN
  have hr : r ≠ 0 := fun h0 => hu (by rw [h0, zero_pow (by omega)])
  refine Set.mem_biUnion (x := r • v) (fun i => ?_) ⟨y', e, hv.unit_smul hr.isUnit⟩
  have e₁ : Finset.univ.val.map (fun x => (r • v) x ^ M) =
      (Finset.univ.val.map (fun x => v x ^ M)).map (fun z => r ^ M • z) := by
    rw [Multiset.map_map]
    exact Multiset.map_congr rfl fun x _ => mul_pow _ _ _
  show (Finset.univ.val.map (fun x => (r • v) x ^ M)).esymm ((i : ℕ) + 1) ^ (N / (((i : ℕ) + 1) * M)) = E i
  rw [e₁, ← Multiset.pow_smul_esymm, hE, smul_eq_mul, mul_pow, ← pow_mul, ← pow_mul, ← Nat.mul_assoc, Nat.mul_comm M,
    Nat.mul_div_cancel' (hd i)]
end GlobalTheory.ThetaQuasiFinite
