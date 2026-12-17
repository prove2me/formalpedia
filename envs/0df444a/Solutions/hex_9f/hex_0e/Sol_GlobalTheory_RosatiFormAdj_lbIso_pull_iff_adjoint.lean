-- Prove2me | solution 1 for GlobalTheory.RosatiFormAdj.lbIso_pull_iff_adjoint
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T03:38:17.857495+00:00
-- url     : https://prove2.me/submissions/ae93215b-b0a6-4ca7-882d-5e1a988eda22

import Mathlib
import Definitions.hex_73.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_Uniformised
import Definitions.hex_5f.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAHOfIsFactorAH
import Definitions.hex_b9.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CubeLineBundleAdjointIffHermFormAdjoint
import Definitions.hex_73.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMumfordBundleIsoSymmetricBirigidifiedComplStatement
import Definitions.hex_bc.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueLinearLiftOfAbelianEndomorphismStatement
import Definitions.hex_44.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilPairingComplexValueUniqueStatement
import Definitions.hex_f3.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAppellHumbertFrameOfExponentialStatement
import Definitions.hex_2f.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CommutatorPairingDiagonalMumfordBundleStatement
import Definitions.hex_e5.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdjointAppellHumbertFormOfMumfordBundleLbIsoStatement
import Definitions.hex_7b.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CubeLineBundleIsoOfAppellHumbertAdjointStatement
import Definitions.hex_80.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfInvNatSmulMemDiscreteSubmoduleStatement
import Definitions.hex_6d.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineBundleIsoPullbackPairOfLambdaBundleIsoStatement
import Definitions.hex_40.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RosatiAdjointIffBiextensionPullbacksIsomorphic
import Theorems.hex_a1.hex_2a.Thm_GlobalTheory_RosatiFormAdj_real_eq_of_exp
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_10.hex_45.Thm_GlobalTheory_AbDual_IsCorrForm_pull
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_e0.hex_ba.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ex
import Theorems.hex_a3.hex_21.Thm_GlobalTheory_FiniteCoh_pi
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_05.hex_b0.Thm_GlobalTheory_FrameBiextId_hF
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_f2.hex_81.Thm_GlobalTheory_GradedPieces_Diag_symm
import Theorems.hex_7b.hex_34.Thm_GlobalTheory_GradedPieces_Diag_trans
import Theorems.hex_b2.hex_15.Thm_GlobalTheory_HermAdjoint_adjoint_of_im
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_0e.hex_f5.Thm_GlobalTheory_IndefiniteRowSideFullHecke_PeriodMapPresentation_IsPeriodMap_map_smul
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_b2.hex_c6.Thm_GlobalTheory_IsoDesc_Eqns_ker
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_22.hex_14.Thm_GlobalTheory_KS_InvHom_pull
import Theorems.hex_d8.hex_02.Thm_GlobalTheory_KeyKa_KoszulEx_Resolves_ex
import Theorems.hex_44.hex_31.Thm_GlobalTheory_KeyLine_IsLinePt_trans
import Theorems.hex_3d.hex_69.Thm_GlobalTheory_LocLift_HasLifts_lift
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_c7.hex_b9.Thm_GlobalTheory_ModFam_IsLev_pull
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_b7.hex_a5.Thm_GlobalTheory_PolFan_Subordinate_trans
import Theorems.hex_6d.hex_be.Thm_GlobalTheory_PsiScalIn_key
import Theorems.hex_16.hex_92.Thm_GlobalTheory_Published_HeckeLAdicCharacter_full
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_bd.hex_1d.Thm_GlobalTheory_SS_FrobSub_Raises_pull
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_ac.hex_71.Thm_GlobalTheory_SW_TransComp_key
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_dd.hex_81.Thm_GlobalTheory_SharpAdjoint_isLB_linComb
import Theorems.hex_1b.hex_c4.Thm_GlobalTheory_SimilUnit_IsVal_pull
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_b8.hex_7b.Thm_GlobalTheory_T_adjoint_appellHumbertForm_of_mumfordBundle_lbIso
import Theorems.hex_5d.hex_2c.Thm_GlobalTheory_T_commutator_pairing_diagonal_mumford_bundle
import Theorems.hex_44.hex_0a.Thm_GlobalTheory_T_cubeLineBundle_iso_of_appellHumbert_adjoint
import Theorems.hex_7c.hex_ad.Thm_GlobalTheory_T_eq_zero_of_inv_nat_smul_mem_discrete_submodule
import Theorems.hex_d1.hex_62.Thm_GlobalTheory_T_existsUnique_linear_lift_of_abelianEndomorphism
import Theorems.hex_51.hex_5d.Thm_GlobalTheory_T_exists_appellHumbertFrame_of_exponential
import Theorems.hex_64.hex_3b.Thm_GlobalTheory_T_exists_mumford_bundle_iso_symmetric_birigidified_complex
import Theorems.hex_8e.hex_e0.Thm_GlobalTheory_T_lineBundleIso_pullback_pair_of_lambdaBundle_iso
import Theorems.hex_18.hex_86.Thm_GlobalTheory_T_weilPairing_complex_value_unique
import Theorems.hex_90.hex_26.Thm_GlobalTheory_TorsionLift_Im_pull
import Theorems.hex_e0.hex_ee.Thm_GlobalTheory_TorsionLift_Tp_pull
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_a2.hex_06.Thm_GlobalTheory_UU_IsWt_pull
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_5e.hex_47.Thm_GlobalTheory_Weight_IsConj_pull
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_45.hex_be.Thm_ReciprocityTheory_ChartRestriction_G_FD_BlockIdentityExpansion_key
import Theorems.hex_fe.hex_67.Thm_ReciprocityTheory_ChartRestriction_G_FD_Data_hsym
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_9f.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pull_isLB
import Theorems.hex_80.hex_bb.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimC_key
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_7e.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_linComb
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm
import Theorems.hex_ca.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_trans
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_18.hex_1d.Thm_ReciprocityTheory_PGsh_L2_h3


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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.PELU
open scoped Matrix
open GlobalTheory.UPel.HT
open GlobalTheory GlobalTheory.RosatiFormAdj
namespace GlobalTheory.RosatiFormAdj
theorem _root_.solution : ∀ (A : Over (Sp ℂ)) [GrpObj A] [IsCommMonObj A] (g : ℕ), IsAbelianScheme A → SmoothOfRelativeDimension g A.hom → ∀ P : LB (G2 A).left, P.IsLB → (∃ t : (P.pull (lift (1 : A ⟶ A) (𝟙 A)).left).Gen, t.IsGen) → (∃ t : (P.pull (lift (𝟙 A) (1 : A ⟶ A)).left).Gen, t.IsGen) → LBIso P (P.pull (lift (snd A A) (fst A A)).left) → Out.RelAmple A (P.pull (lift (𝟙 A) (𝟙 A)).left) → ∀ (e : (Fin g → ℂ) → (Over.mk (𝟙 (Sp ℂ)) ⟶ A)) (La : Type) [AddCommGroup La] (Q : La →+ (Fin g → ℂ)) (EF : LinearMap.BilinForm ℤ La), IsExp (𝟙 (Sp ℂ)) e → Function.Injective Q → (∀ z, e z = 1 ↔ z ∈ Q.range) → (∀ (k : ℕ) (a b : La) (c : ℂˣ), 0 < k → (c : ℂ) = Complex.exp (-(2 * Real.pi * Complex.I) * (EF a b : ℂ) / k) → Out.WeilIs A (P.pull (lift (𝟙 A) (𝟙 A)).left) k (e ((k : ℂ)⁻¹ • Q a)) (e ((k : ℂ)⁻¹ • Q b)) (unitOn c)) → ∀ (f f' : A ⟶ A) (u u' : La →+ La), IsMonHom f → IsMonHom f' → (∀ (k : ℕ) x, 0 < k → e ((k : ℂ)⁻¹ • Q (u x)) = e ((k : ℂ)⁻¹ • Q x) ≫ f) → (∀ (k : ℕ) x, 0 < k → e ((k : ℂ)⁻¹ • Q (u' x)) = e ((k : ℂ)⁻¹ • Q x) ≫ f') → (LBIso (P.pull (lift (fst A A ≫ f) (snd A A)).left) (P.pull (lift (fst A A) (snd A A ≫ f')).left) ↔ ∀ x y, EF (u x) y = EF x (u' y)) := by
  intro A _ _ g hA hg P hP h1 h2 hsym hamp e La _ Q EF he hQ hker hW f f' u u' hf hf' hu hu'
  obtain ⟨M, hM, hPM⟩ := GlobalTheory.T.exists_mumford_bundle_iso_symmetric_birigidified_complex A g hA hg P hP h1 h2 hsym
  obtain ⟨v, Hm, χ, hve, hAH⟩ := GlobalTheory.T.exists_appellHumbertFrame_of_exponential A g hA hg e he M hM
  have hN : (P.pull (lift (𝟙 A) (𝟙 A)).left).IsLB := pull_isLB hP _
  have hND := GlobalTheory.T.lineBundleIso_pullback_pair_of_lambdaBundle_iso A P M hP hM hPM A (𝟙 A) (𝟙 A)
  have hmem : ∀ z, z ∈ v.Λ ↔ z ∈ Q.range := fun z => (v.ker z).symm.trans (by rw [hve]; exact hker z)
  have hEF : ∀ a b, (EF a b : ℝ) = 2 * (hermForm Hm (Q a) (Q b)).im := by
    intro a b
    apply real_eq_of_exp
    intro k hk
    have hc := Complex.exp_ne_zero (-(2 * Real.pi * Complex.I) * (EF a b : ℂ) / k)
    have hc' := Complex.exp_ne_zero (-(2 * Real.pi * Complex.I) * (((2 * (hermForm Hm (Q a) (Q b)).im : ℝ)) : ℂ) / k)
    have w1 := hW k a b (Units.mk0 _ hc) hk rfl
    have w2 := GlobalTheory.T.commutator_pairing_diagonal_mumford_bundle A g hA hg M v Hm χ hM hAH _ hN hND hamp k (Q a) (Q b) (Units.mk0 _ hc') hk
      ((hmem _).2 ⟨a, rfl⟩) ((hmem _).2 ⟨b, rfl⟩) rfl
    rw [hve, hve] at w2
    exact congrArg Units.val (GlobalTheory.T.weilPairing_complex_value_unique (Sp ℂ) A g hA hg _ hN (𝟙 (Sp ℂ)) k _ _ _ _ w1 w2)
  obtain ⟨F, hF, -⟩ := GlobalTheory.T.existsUnique_linear_lift_of_abelianEndomorphism (Sp ℂ) A g hA hg (𝟙 (Sp ℂ)) e e f he he hf
  obtain ⟨F', hF', -⟩ := GlobalTheory.T.existsUnique_linear_lift_of_abelianEndomorphism (Sp ℂ) A g hA hg (𝟙 (Sp ℂ)) e e f' he he hf'
  have hlift : ∀ (G : (Fin g → ℂ) →ₗ[ℂ] (Fin g → ℂ)) (φ : A ⟶ A) (w : La →+ La), (∀ z, e (G z) = e z ≫ φ) →
      (∀ (k : ℕ) x, 0 < k → e ((k : ℂ)⁻¹ • Q (w x)) = e ((k : ℂ)⁻¹ • Q x) ≫ φ) → ∀ x, G (Q x) = Q (w x) := by
    intro G φ w hG hw x
    refine sub_eq_zero.1 (GlobalTheory.T.eq_zero_of_inv_nat_smul_mem_discrete_submodule g v.Λ v.discrete (G (Q x) - Q (w x)) fun k hk => ?_)
    refine (hmem _).2 ((hker _).1 ?_)
    have e1 : e ((k : ℂ)⁻¹ • G (Q x)) = e ((k : ℂ)⁻¹ • Q (w x)) := by
      rw [← map_smul, hG, hw k x hk]
    have e2 := he.1 ((k : ℂ)⁻¹ • (G (Q x) - Q (w x))) ((k : ℂ)⁻¹ • Q (w x))
    rw [← smul_add, sub_add_cancel, e1] at e2
    exact mul_eq_right.1 e2.symm
  have hFQ := hlift F f u hF hu
  have hFQ' := hlift F' f' u' hF' hu'
  have hvF : ∀ z, v.ex (F z) = v.ex z ≫ f := fun z => by rw [hve, hve]; exact hF z
  have hvF' : ∀ z, v.ex (F' z) = v.ex z ≫ f' := fun z => by rw [hve, hve]; exact hF' z
  have hisoL := GlobalTheory.T.lineBundleIso_pullback_pair_of_lambdaBundle_iso A P M hP hM hPM (A ⊗ A) (fst A A ≫ f) (snd A A)
  have hisoR := GlobalTheory.T.lineBundleIso_pullback_pair_of_lambdaBundle_iso A P M hP hM hPM (A ⊗ A) (fst A A) (snd A A ≫ f')
  have hcl : ∀ (a b : A ⊗ A ⟶ A), (cubeLB A ![a, b] M).IsLB := fun a b => LB.isLB_linComb hM _ _
  have key : LBIso (P.pull (lift (fst A A ≫ f) (snd A A)).left) (P.pull (lift (fst A A) (snd A A ≫ f')).left) ↔
      LBIso (cubeLB A ![fst A A ≫ f, snd A A] M) (cubeLB A ![fst A A, snd A A ≫ f'] M) := by
    constructor
    · intro h
      exact LBIso.trans (hcl _ _) (pull_isLB hP _) (hcl _ _) hisoL.symm
        (LBIso.trans (pull_isLB hP _) (pull_isLB hP _) (hcl _ _) h hisoR)
    · intro h
      exact LBIso.trans (pull_isLB hP _) (hcl _ _) (pull_isLB hP _) hisoL
        (LBIso.trans (hcl _ _) (hcl _ _) (pull_isLB hP _) h hisoR.symm)
  rw [key]
  constructor
  · intro h x y
    have := GlobalTheory.T.adjoint_appellHumbertForm_of_mumfordBundle_lbIso A g hA hg _ hN hamp M v Hm χ hM hAH f f' F F' hf hf' hvF hvF' h (Q x) (Q y)
    have hh : ((EF (u x) y : ℤ) : ℝ) = ((EF x (u' y) : ℤ) : ℝ) := by
      rw [hEF, hEF, ← hFQ, ← hFQ', this]
    exact_mod_cast hh
  · intro h
    apply GlobalTheory.T.cubeLineBundle_iso_of_appellHumbert_adjoint A g hA hg _ hN hamp M v Hm χ hM hAH f f' F F' hf hf' hvF hvF'
    refine GlobalTheory.HermAdjoint.adjoint_of_im Hm F F' _ v.full fun a ha b hb => ?_
    obtain ⟨x, rfl⟩ := (hmem a).1 ha
    obtain ⟨y, rfl⟩ := (hmem b).1 hb
    have h1 := hEF (u x) y
    have h2 := hEF x (u' y)
    have h3 : ((EF (u x) y : ℤ) : ℝ) = ((EF x (u' y) : ℤ) : ℝ) := by rw [h x y]
    rw [hFQ, hFQ']
    linarith
end GlobalTheory.RosatiFormAdj
