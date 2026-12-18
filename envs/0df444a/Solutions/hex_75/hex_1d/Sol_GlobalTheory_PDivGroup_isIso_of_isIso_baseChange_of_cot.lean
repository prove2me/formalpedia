-- Prove2me | solution 1 for GlobalTheory.PDivGroup.isIso_of_isIso_baseChange_of_cot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-18T02:25:19.729478+00:00
-- url     : https://prove2.me/submissions/46af6dd4-9372-4600-8b1c-ac42c667cab8

import Mathlib
import Definitions.hex_3a.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsMulVal
import Definitions.hex_b7.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegralCartierDualStatement
import Definitions.hex_eb.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CartierDualIntegralCounitStatement
import Definitions.hex_b2.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CotangentDimsLeHeightStatement
import Definitions.hex_82.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteHopfPointsSeparateStatement
import Definitions.hex_77.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DUnitMemRangeOfMemKerIdeal
import Definitions.hex_28.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PrismaticDieudonnePerfdIff
import Definitions.hex_c2.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIsoOfGenericPolarization
import Theorems.hex_52.hex_96.Thm_GlobalTheory_PolIso_inj_of_bc
import Theorems.hex_29.hex_5a.Thm_GlobalTheory_PolIso_exists_integral_of_local
import Theorems.hex_f1.hex_9f.Thm_GlobalTheory_PolIso_gens
import Theorems.hex_a5.hex_ac.Thm_Formalism_L2_DIV_DivClauses_height
import Theorems.hex_b9.hex_84.Thm_Formalism_L2_Host_HChar_IsUnitary_inv
import Theorems.hex_6d.hex_1a.Thm_Formalism_L2_Host_HChar_LevelLe_inv
import Theorems.hex_9d.hex_77.Thm_Formalism_L2_Host_HChar_TrivOn_inv
import Theorems.hex_e5.hex_e8.Thm_Formalism_L2_Host_HChar_UnrAt_inv
import Theorems.hex_a8.hex_7f.Thm_Formalism_L2_Indef_IndefCols_height
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_34.hex_56.Thm_GlobalTheory_AdicColimit_IsAdicColimit_hom_ext
import Theorems.hex_76.hex_b0.Thm_GlobalTheory_AffineThickening_Lifts_res
import Theorems.hex_7e.hex_0d.Thm_GlobalTheory_ArInt_Model_IsConst_dual
import Theorems.hex_66.hex_a1.Thm_GlobalTheory_ArcPoint_mem_of_pow_mem
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_8e.hex_d1.Thm_GlobalTheory_ConstThickening_res_app
import Theorems.hex_5a.hex_ee.Thm_GlobalTheory_CoverGlue_hom_ext
import Theorems.hex_9a.hex_0e.Thm_GlobalTheory_Ex_ArcLift_mem_of_pow_mem
import Theorems.hex_5b.hex_ca.Thm_GlobalTheory_Ex_ExtModel_mem_of_pow_mem
import Theorems.hex_06.hex_30.Thm_GlobalTheory_Ex_OneGen_UnivBasis_inj
import Theorems.hex_89.hex_37.Thm_GlobalTheory_FlatLine_ConstSec_ext
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_61.hex_76.Thm_GlobalTheory_FullPoint_IsFibre_ext
import Theorems.hex_aa.hex_01.Thm_GlobalTheory_FunDescent_hom_ext
import Theorems.hex_38.hex_0f.Thm_GlobalTheory_GenScheme_hom_ext
import Theorems.hex_17.hex_9b.Thm_GlobalTheory_GeneratorLaw_Rep_inv
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_f2.hex_81.Thm_GlobalTheory_GradedPieces_Diag_symm
import Theorems.hex_7b.hex_34.Thm_GlobalTheory_GradedPieces_Diag_trans
import Theorems.hex_57.hex_ab.Thm_GlobalTheory_GroupGlue_MulCompat_inv
import Theorems.hex_ac.hex_70.Thm_GlobalTheory_HeckeTate_IsUnimod_bij
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_13.hex_66.Thm_GlobalTheory_HermFrame_IsHermFrame_dual
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_2b.hex_7b.Thm_GlobalTheory_KS_DerMorK_res_app
import Theorems.hex_1e.hex_89.Thm_GlobalTheory_KS_DerMor_res_app
import Theorems.hex_d1.hex_d1.Thm_GlobalTheory_KS_GlueDer_res_app
import Theorems.hex_56.hex_53.Thm_GlobalTheory_KernelYoneda_hom_ext
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_0b.hex_75.Thm_GlobalTheory_LieVB_IsEigenProj_dual
import Theorems.hex_b1.hex_23.Thm_GlobalTheory_LocM_At_GIso_ext
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_6d.hex_a3.Thm_GlobalTheory_MatchCoord_MeetsOpens_hom_ext
import Theorems.hex_94.hex_54.Thm_GlobalTheory_ModelSum_rank_eq
import Theorems.hex_b5.hex_44.Thm_GlobalTheory_MulPull_HasGen_inv
import Theorems.hex_88.hex_17.Thm_GlobalTheory_PairingLevels_Rep_inv
import Theorems.hex_3b.hex_89.Thm_GlobalTheory_PointwiseRegular_hom_ext
import Theorems.hex_dc.hex_ad.Thm_GlobalTheory_ProjPoint_hom_ext
import Theorems.hex_d2.hex_87.Thm_GlobalTheory_Published_FormalAlgebraisation_Morphisms_hom_ext
import Theorems.hex_07.hex_d9.Thm_GlobalTheory_QuotientDescent_hom_ext
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_ac.hex_5b.Thm_GlobalTheory_RelExp_HolAt_inv
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ef.hex_96.Thm_GlobalTheory_SS_ArcInf_IsChart_hom_ext
import Theorems.hex_35.hex_07.Thm_GlobalTheory_SS_ArcInf_Red_inv
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_95.hex_3e.Thm_GlobalTheory_SS_FrobField_Q_res
import Theorems.hex_52.hex_48.Thm_GlobalTheory_SS_OrdProd_JacEq_res
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_d6.hex_33.Thm_GlobalTheory_ShFam_Pad_GenId_Bdd_symm
import Theorems.hex_13.hex_b3.Thm_GlobalTheory_ShFam_Pad_Pull_Tri_symm
import Theorems.hex_ec.hex_d2.Thm_GlobalTheory_ShFam_Pad_Pull_Tri_trans
import Theorems.hex_fd.hex_0a.Thm_GlobalTheory_Specialise_LocAt_hom_ext
import Theorems.hex_94.hex_df.Thm_GlobalTheory_Specialise_Specializes_inv
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_c7.hex_97.Thm_GlobalTheory_SymFrame_HasGen_inv
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_b1.hex_b9.Thm_GlobalTheory_T_cartier_dual_integral_counit
import Theorems.hex_88.hex_a1.Thm_GlobalTheory_T_exists_integral_cartier_dual
import Theorems.hex_8f.hex_72.Thm_GlobalTheory_T_finite_hopf_points_separate
import Theorems.hex_ec.hex_e8.Thm_GlobalTheory_ThetaCompare_Reg_inv
import Theorems.hex_3a.hex_de.Thm_GlobalTheory_ThetaCone_isPrime
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_8b.hex_48.Thm_GlobalTheory_TwistZero_Triv_inv
import Theorems.hex_9e.hex_35.Thm_GlobalTheory_UT_PhiOrder_Rep_inv
import Theorems.hex_7d.hex_b1.Thm_GlobalTheory_UT_SymFrame_GRep_inv
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_43.hex_8b.Thm_GlobalTheory_VB_ActsThrough_dual
import Theorems.hex_e5.hex_db.Thm_GlobalTheory_VB_IsEquivariant_dual
import Theorems.hex_22.hex_34.Thm_GlobalTheory_WeightPoint_HasWtGen_inv
import Theorems.hex_83.hex_0e.Thm_GlobalTheory_Weight_IsConj_dual
import Theorems.hex_16.hex_58.Thm_GlobalTheory_Weight_IsSmooth_dual
import Theorems.hex_58.hex_66.Thm_GlobalTheory_ZH_PowSec_Reg_inv
import Theorems.hex_e1.hex_6b.Thm_GlobalTheory_ZH_TorusVal_NormIs_inv
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_39.hex_d0.Thm_GlobalTheory_ZM_SFam_hom_ext
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_75.hex_79.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_LUPf_LowU_inv
import Theorems.hex_68.hex_eb.Thm_ReciprocityTheory_ChartRestriction_G_FD_MajorantOperators_zero_mem
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_bd.hex_a1.Thm_ReciprocityTheory_ChartRestriction_G_Semi_Nb_inj
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm
import Theorems.hex_ca.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_trans
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_99.hex_b8.Thm_ReciprocityTheory_L2DbarEstimates_I_dual
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext
import Theorems.hex_92.hex_b5.Thm_Reformulated_AutPerF_Acris_hom_ext
import Theorems.hex_2e.hex_d8.Thm_Reformulated_AutPerF_BdR_hom_ext
import Theorems.hex_f9.hex_59.Thm_Reformulated_AutPerF_Bst_hom_ext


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
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField WithConv
open scoped TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.PerfdLat GlobalTheory.GroupBplus GlobalTheory.GroupBplus.Aff
open Coalgebra Bialgebra
open GlobalTheory.DeRham (spOver spOver_comp)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.PolIso
namespace GlobalTheory.PDivGroup
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (R K : Type) [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [Field K] [IsAlgClosed K] [CharZero K] [Algebra R K] [IsFractionRing R K] (GG : PDivGroup p R) (φ : GG ⟶ GG.dual) (g : ℕ), GG.height = 2 * g → IsIso (PDivGroup.baseChangeMap K φ) → (∀ (k : Type) [Field k] [IsAlgClosed k] [CharP k p] [Algebra R k], g ≤ Module.finrank k (k ⊗[R] Cot R (GG.A 1))) → IsIso φ := by
  intro p _ R K _ _ _ _ _ _ _ _ GG φ g hh hK hk
  have hbc : ∀ n, Function.Injective (bcMap K (φ.app n)) := by
    intro n a b hab
    have e := congrArg (fun f => Hom.app f n) (IsIso.inv_hom_id (baseChangeMap K φ))
    have e' : ∀ c, (Hom.app (inv (baseChangeMap K φ)) n) (bcMap K (φ.app n) c) = c := fun c =>
      DFunLike.congr_fun e c
    rw [← e' a, ← e' b]
    exact congrArg _ hab
  have bij : ∀ n, Function.Bijective (φ.app n) := by
    intro n
    have inj : Function.Injective (φ.app n) := inj_of_bc (φ.app n) (hbc n)
    obtain ⟨Λ, hΛ, hε⟩ := exists_integral_of_local (D := GG.dual.A n) ((p : R) ^ (n * g)) (fun q hq => by
      by_cases hp : (p : R) ∈ q
      · obtain ⟨x, r, hr, hx⟩ := gens p R GG g hh hk n q hp
        obtain ⟨k, Λ, hΛ, hε⟩ := GlobalTheory.T.exists_integral_cartier_dual R (GG.dual.A n) g x r ((p : R) ^ n) hx
          (fun w => GG.dual.pow_smul_cot n w)
        refine ⟨r ^ k, fun h => hr (hq.isPrime.mem_of_pow_mem k h), Λ, hΛ, ?_⟩
        rw [hε, pow_mul]
      · obtain ⟨k, Λ, hΛ, hε⟩ := GlobalTheory.T.exists_integral_cartier_dual R (GG.dual.A n) g 0 ((p : R) ^ n) ((p : R) ^ n)
          (fun w => by rw [GG.dual.pow_smul_cot n w]; exact zero_mem _)
          (fun w => GG.dual.pow_smul_cot n w)
        refine ⟨((p : R) ^ n) ^ k, fun h => hp (hq.isPrime.mem_of_pow_mem n
          (hq.isPrime.mem_of_pow_mem k h)), Λ, hΛ, ?_⟩
        rw [hε, pow_mul])
    have hcard := (GlobalTheory.T.finite_hopf_points_separate R K (GG.A n)).2.2 ⟨⊥, Ideal.isPrime_bot⟩
    rw [GG.rank_eq n] at hcard
    refine ⟨inj, GlobalTheory.T.cartier_dual_integral_counit R K (GG.A n) (φ.app n) Λ ((p : R) ^ (n * g)) hΛ hε ?_ inj⟩
    rw [← hcard, hh, map_pow, map_natCast, ← pow_mul]
    push_cast
    ring_nf
  let e : GG ≅ GG.dual :=
    { hom := φ
      inv := ⟨fun n => ((BialgEquiv.ofBijective (φ.app n) (bij n)).symm : GG.A n →ₐc[R] GG.dual.A n),
        fun n => BialgHom.ext fun a => by
          obtain ⟨b, rfl⟩ := (bij (n + 1)).2 a
          have k := fun m x => (BialgEquiv.ofBijective (φ.app m) (bij m)).symm_apply_apply x
          exact (congrArg (GG.dual.res n) (k (n + 1) b)).trans
            ((k n _).symm.trans (congrArg (BialgEquiv.ofBijective (φ.app n) (bij n)).symm
              (res_app φ n b).symm))⟩
      hom_inv_id := hom_ext fun n => BialgHom.ext fun a =>
        (BialgEquiv.ofBijective (φ.app n) (bij n)).apply_symm_apply a
      inv_hom_id := hom_ext fun n => BialgHom.ext fun a =>
        (BialgEquiv.ofBijective (φ.app n) (bij n)).symm_apply_apply a }
  exact e.isIso_hom
end GlobalTheory.PDivGroup
