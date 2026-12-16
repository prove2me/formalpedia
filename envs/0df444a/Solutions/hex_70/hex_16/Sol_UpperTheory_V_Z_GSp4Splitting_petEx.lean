-- Prove2me | solution 1 for UpperTheory.V.Z.GSp4Splitting.petEx
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-15T23:00:46.073139+00:00
-- url     : https://prove2.me/submissions/2ad27a04-a1ee-4c35-8a66-cc0ea982ebc3

import Definitions.hex_b3.hex_32.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_GL4GeometricSide_InnerEq
import Definitions.hex_29.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormalisedCuspFormL2Bounded
import Definitions.hex_99.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LieActionSkewAdjointL2
import Definitions.hex_bf.hex_71.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspRapidDecaySiegelGL
import Definitions.hex_14.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GaloisRepresentationAdmitted
import Definitions.hex_dd.hex_33.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsThetaInvolution
import Definitions.hex_f1.hex_97.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsRightHaarMeasure
import Definitions.hex_6e.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIrreducibleFixed
import Definitions.hex_61.hex_6b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_GL4GeometricSide_ExistsClass
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_f4.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_map_zero
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_55.hex_70.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_add
import Theorems.hex_76.hex_4d.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_zero
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_93.hex_00.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_Equi_trans
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_2e.hex_3b.Thm_Formalism_HermitianLattices_CumulantEstimateDefs_CumulantEstimates_inner
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_94.hex_b9.Thm_Formalism_L2_NG_AlgWt_Iso_trans
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_a1.hex_50.Thm_Formalism_L2_NG_IsoRep_trans
import Theorems.hex_2f.hex_e0.Thm_Formalism_L2_NT_IsTeich_map_zero
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_39.hex_d7.Thm_GlobalTheory_AutomorphicL2Unitary_MemL2Quotient_inner_toL2_eq_theta_pairing
import Theorems.hex_4b.hex_b0.Thm_GlobalTheory_Chain_LiftReg_Tame_comp
import Theorems.hex_1d.hex_68.Thm_GlobalTheory_CompanionTheory_AdelicHaar_exists_haar_rightInvariant
import Theorems.hex_19.hex_13.Thm_GlobalTheory_CompanionTheory_ConstTerm_continuous_of_isOpen_stab
import Theorems.hex_72.hex_54.Thm_GlobalTheory_CompanionTheory_CuspFinGL_cuspFormsBoundedGL
import Theorems.hex_cf.hex_77.Thm_GlobalTheory_CompanionTheory_CuspForms_memL2_and_bounded_of_normalised
import Theorems.hex_9e.hex_63.Thm_GlobalTheory_CompanionTheory_OnlyStab_thetaA_invol
import Theorems.hex_39.hex_59.Thm_GlobalTheory_CompanionTheory_PeterssonSkew_lie_skew_adjoint
import Theorems.hex_4b.hex_22.Thm_GlobalTheory_CompanionTheory_PeterssonSkew_pet_mul_right
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_CompanionTheory_TwY_ThInv_lieD_theta
import Theorems.hex_96.hex_a8.Thm_GlobalTheory_CompanionTheory_TwY_ThInv_thV_apply
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_e4.hex_51.Thm_GlobalTheory_CuspRep_ContAut_continuous_of_isOpen_stab
import Theorems.hex_f8.hex_c1.Thm_GlobalTheory_FockAnalytic_OneStep_comp
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_a7.hex_85.Thm_GlobalTheory_GaugeEx_HermMod_Scales_comp
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_09.hex_35.Thm_GlobalTheory_NormSum_Pair_sq_nonneg
import Theorems.hex_f9.hex_ed.Thm_GlobalTheory_Orb_IsGroupCoord_comp
import Theorems.hex_8c.hex_dc.Thm_GlobalTheory_Published_SvN_Splits_comp
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_d7.hex_f5.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_sq
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_0c.hex_96.Thm_GlobalTheory_RowTest_Choice_RealOK_inj
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_06.hex_f0.Thm_GlobalTheory_SmVec_GelfScalar_LinAdjOn_comp
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_a5.hex_bb.Thm_GlobalTheory_TypeSum_IsAvg_comp
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_55.hex_b0.Thm_GroundTheory_Automorphic_Sobolev_HasOrder_comp
import Theorems.hex_9a.hex_48.Thm_GroundTheory_Automorphic_Sobolev_IsLocal_comp
import Theorems.hex_a5.hex_9a.Thm_GroundTheory_Automorphic_Sobolev_OpBound_comp
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
import Theorems.hex_a6.hex_a5.Thm_P2M_GlobalTheory_CuspRep_CuspidalL2GL_toL2__injective_4ed8dfd5c677
import Theorems.hex_e1.hex_e4.Thm_PositivityTheory_Rg_HF_GL_cuspFormsBoundedGL
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open UpperTheory.V.Z.GSp4Splitting PositivityTheory.RgBcC PositivityTheory.RgBcC.RealD PositivityTheory.Rg.BcB.Desc
open NumberField GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL GlobalTheory.GKCoh MeasureTheory GlobalTheory.CompanionTheory.TwY.ThInv
open PositivityTheory.Rg.BcB (thetaA)
private theorem exists_class (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) (π : CuspSub E n)
    (hπ : GlobalTheory.DiscSpec.IsNormalised π) :
    ∃ B : π.V →ₗ⋆[ℂ] π.V →ₗ[ℂ] ℂ, (∀ φ ψ, starRingEnd ℂ (B φ ψ) = B ψ φ) ∧ (∀ φ, 0 ≤ (B φ φ).re) ∧
      (∀ φ, φ ≠ 0 → 0 < (B φ φ).re) ∧ (∀ (X : Lie E n) φ ψ, B (lieOp π X φ) ψ + B φ (lieOp π X ψ) = 0) ∧
      ∀ (g : GA E n) (φ ψ φ' ψ' : π.V), (∀ x, φ'.1.1 x = φ.1.1 (x * g)) → (∀ x, ψ'.1.1 x = ψ.1.1 (x * g)) →
        B φ' ψ' = B φ ψ := by
  obtain ⟨μ, hμ, hμ'⟩ := GlobalTheory.CompanionTheory.AdelicHaar.exists_haar_rightInvariant E n
  have hl := GlobalTheory.CompanionTheory.CuspForms.memL2_and_bounded_of_normalised GlobalTheory.CompanionTheory.CuspFinGL.cuspFormsBoundedGL E n μ π hπ
  have hm : ∀ φ ∈ π.V, GlobalTheory.AutomorphicL2Unitary.MemL2Quotient (GlobalTheory.UnitaryBC.latticeGL E n) μ φ.1 := fun φ hφ => (hl φ hφ).1
  have inj : Function.Injective (toL2ₗ μ π.V hm) :=
    toL2ₗ_injective hm fun ψ hψ => ContAut.continuous_of_isOpen_stab E n ψ (π.cusp ψ hψ).1.level
  have sq : ∀ φ : π.V, (inner ℂ (toL2ₗ μ π.V hm φ) (toL2ₗ μ π.V hm φ)).re = ‖toL2ₗ μ π.V hm φ‖ ^ 2 := fun φ =>
    inner_self_eq_norm_sq (𝕜 := ℂ) _
  refine ⟨((innerₛₗ ℂ).comp (toL2ₗ μ π.V hm)).compl₂ (toL2ₗ μ π.V hm), fun φ ψ =>
    inner_conj_symm (𝕜 := ℂ) (toL2ₗ μ π.V hm ψ) (toL2ₗ μ π.V hm φ), fun φ => ?_,
    fun φ hφ => ?_, fun X φ ψ => ?_, fun g φ ψ φ' ψ' h h' => ?_⟩
  · exact (sq φ).symm ▸ sq_nonneg _
  · exact (sq φ).symm ▸ pow_pos (norm_pos_iff.2 fun e => hφ (inj (e.trans (map_zero _).symm))) 2
  · have e := GlobalTheory.CompanionTheory.PeterssonSkew.lie_skew_adjoint E n μ π hm (fun φ hφ => (hl φ hφ).2) X ψ φ
    exact (add_comm _ _).trans (add_eq_zero_iff_eq_neg.2 e)
  · change inner ℂ (hm _ φ'.2).toL2 (hm _ ψ'.2).toL2 = inner ℂ (hm _ φ.2).toL2 (hm _ ψ.2).toL2
    rw [GlobalTheory.AutomorphicL2Unitary.MemL2Quotient.inner_toL2_eq_theta_pairing, GlobalTheory.AutomorphicL2Unitary.MemL2Quotient.inner_toL2_eq_theta_pairing, funext h, funext h']
    exact GlobalTheory.CompanionTheory.PeterssonSkew.pet_mul_right μ (hm _ ψ.2) (hm _ φ.2) g
end

set_option autoImplicit false
open UpperTheory.V.Z.GSp4Splitting PositivityTheory.RgBcC PositivityTheory.RgBcC.RealD PositivityTheory.Rg.BcB.Desc
open NumberField GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL GlobalTheory.GKCoh MeasureTheory GlobalTheory.CompanionTheory.TwY.ThInv
open PositivityTheory.Rg.BcB (thetaA)
namespace UpperTheory.V.Z.GSp4Splitting
theorem _root_.solution :
    PetEx := by
  intro E _ _ _ n _ π hθ
  obtain ⟨B, hc, h0, hp, hL, hg⟩ := exists_class E n π hθ.1
  have hv := thV_apply π hθ
  set T := thV π hθ
  have hTL : ∀ (X : Lie E n) (φ : π.V), T (lieOp π X φ) = -lieOp π (adjH X) (T φ) := fun X φ => by
    refine Subtype.ext (Subtype.ext (funext fun x => ?_))
    have e : φ.1.1 = fun y => (T φ).1.1 (thetaA E n y) := funext fun y => by
      rw [hv, GlobalTheory.CompanionTheory.OnlyStab.thetaA_invol]
    have e2 := lieD_theta X (T φ).1.2 (thetaA E n x)
    rw [← e, GlobalTheory.CompanionTheory.OnlyStab.thetaA_invol] at e2
    exact (hv _ x).trans e2
  have ev : ∀ φ ψ, (B + (B.comp T).compl₂ T) φ ψ = B φ ψ + B (T φ) (T ψ) := fun _ _ => rfl
  refine ⟨B + (B.comp T).compl₂ T, fun φ ψ => ?_, fun φ hφ => ?_, fun X φ ψ => ?_, fun g φ ψ φ' ψ' h h' => ?_,
    fun φ ψ φ' ψ' h h' => ?_⟩
  · rw [ev, ev, map_add, hc, hc]
  · rw [ev, Complex.add_re]
    exact add_pos_of_pos_of_nonneg (hp φ hφ) (h0 _)
  · have e1 := hL X φ ψ
    have e2 := hL (adjH X) (T φ) (T ψ)
    rw [ev, ev, hTL, hTL, map_neg, map_neg, LinearMap.neg_apply]
    linear_combination e1 - e2
  · rw [ev, ev, hg g φ ψ φ' ψ' h h', hg (thetaA E n g) (T φ) (T ψ) (T φ') (T ψ')] <;> intro x
    · rw [hv, hv, h, map_mul, GlobalTheory.CompanionTheory.OnlyStab.thetaA_invol]
    · rw [hv, hv, h', map_mul, GlobalTheory.CompanionTheory.OnlyStab.thetaA_invol]
  · have k : ∀ a a' : π.V, (∀ x, a'.1.1 x = a.1.1 (thetaA E n x)) → T a = a' ∧ T a' = a := fun a a' e =>
      ⟨Subtype.ext (Subtype.ext (funext fun x => (hv a x).trans (e x).symm)),
        Subtype.ext (Subtype.ext (funext fun x => by rw [hv, e, GlobalTheory.CompanionTheory.OnlyStab.thetaA_invol]))⟩
    rw [ev, ev, (k _ _ h).1, (k _ _ h).2, (k _ _ h').1, (k _ _ h').2, add_comm]
end UpperTheory.V.Z.GSp4Splitting
