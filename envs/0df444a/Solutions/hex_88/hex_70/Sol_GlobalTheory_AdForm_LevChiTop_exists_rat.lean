-- Prove2me | solution 1 for GlobalTheory.AdForm.LevChiTop.exists_rat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T07:51:01.899771+00:00
-- url     : https://prove2.me/submissions/b11d930f-0ac6-40dc-a0f4-ae51c4e29389

import Mathlib
import Definitions.hex_dd.hex_3d.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PinColL
import Definitions.hex_ed.hex_27.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_TopLevExists
import Definitions.hex_98.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_StpTopIdxEq
import Definitions.hex_4b.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExtMMulVecFix
import Definitions.hex_32.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLevelElt
import Definitions.hex_39.hex_47.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsPtOfOfRat
import Definitions.hex_5c.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueColumnSpacesStandardInFrameCoords
import Definitions.hex_17.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LevelHyperspecialTrivialCharacterSplitsOffPlaces
import Definitions.hex_32.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ChiPowOfLevG
import Theorems.hex_95.hex_76.Thm_GlobalTheory_AdForm_LevChiTop_Deep_ext
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_23.hex_07.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_ext
import Theorems.hex_b1.hex_28.Thm_Formalism_FourierDecayAlt_P_NormBallVolumes_one_mem
import Theorems.hex_2e.hex_d1.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_ext
import Theorems.hex_3b.hex_81.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Bd_mul_mem
import Theorems.hex_40.hex_31.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Sm_mul_mem
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_93.hex_00.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_Equi_trans
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_79.hex_49.Thm_Formalism_InvariantFactorPaths_GelfandTsetlinBases_val_one
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_0f.hex_1a.Thm_Formalism_L2_Col_SameAt_trans
import Theorems.hex_7c.hex_3f.Thm_Formalism_L2_Col_WmSchw_insert
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_da.hex_74.Thm_Formalism_L2_SG_Pf_LatDictZ_Z5_val_one
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_6d.hex_02.Thm_Formalism_L2_Th1_A_IsDer_map_pow
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_0d.hex_df.Thm_Formalism_LT_TorsProof_one_mem
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_7a.hex_a6.Thm_Formalism_MainNotions_ExistsIdealDenominator_ConjPl_symm
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_47.hex_a2.Thm_GlobalTheory_GalTheta_IsTr_trans
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_c0.hex_3a.Thm_GlobalTheory_LFun_val_one
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_ec.hex_9a.Thm_GlobalTheory_Mass_UnimodLoc_exists_unitary
import Theorems.hex_cb.hex_e0.Thm_GlobalTheory_Mem_Col2_AdLift_exists_unitary
import Theorems.hex_c4.hex_46.Thm_GlobalTheory_Mem_Col2_AdT_AdelicValuationDictionary_vAlg
import Theorems.hex_d0.hex_51.Thm_GlobalTheory_Mem_Col2_AdT_CongE_symm
import Theorems.hex_1a.hex_49.Thm_GlobalTheory_Mem_Col2_AdT_OnePrime_exists_root_rat
import Theorems.hex_f0.hex_54.Thm_GlobalTheory_Mem_Col2_ColIn_Ok_hm
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_ab.hex_eb.Thm_GlobalTheory_ThFr_Gauss_one_mem
import Theorems.hex_38.hex_4a.Thm_GlobalTheory_ZH_RatModel_val_one
import Theorems.hex_98.hex_66.Thm_PI_PolynomialProperness_GN_mul_mem
import Theorems.hex_24.hex_c2.Thm_PI_PolynomialProperness_GN_one_mem
import Theorems.hex_f8.hex_7d.Thm_PI_QnHermHaar_starE
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_e1.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_mul_mem
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.LFun.val_one



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AdForm GlobalTheory.AdForm.LevChiTop
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.Mem.Col2.AdT Matrix
open GlobalTheory.Mem.Col2.TilX
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] [StarRing E]
namespace GlobalTheory.AdForm.LevChiTop
theorem _root_.solution (hc : CMData F E) {n m : ℕ} (hm : 0 < m) (Q : Finset (HeightOneSpectrum (𝓞 E))) (hQ : ∀ P ∈ Q, conjPrime₂ P ∉ Q)
    (H : Subgroup (GL (Fin n) (AfE F E))) (hH : ∀ P ∈ Q, ∃ N : ℕ, ∀ w ∈ UAd hc n, Deep P N w → w ^ m ∈ H)
    (g : GL (Fin n) (AfE F E)) :
    ∃ z ∈ H, ∀ P ∈ Q, ∃ γ : GL (Fin n) E, ∀ r s, adAt F P ((g * z).1 r s) = algebraMap E (P.adicCompletion E) (γ.1 r s) := by
  classical
  suffices h : ∀ S : Finset (HeightOneSpectrum (𝓞 E)), S ⊆ Q → ∃ z ∈ H, ∀ P ∈ S, ∃ γ : GL (Fin n) E,
      Matrix.GeneralLinearGroup.map (adAt F P) (g * z) = Matrix.GeneralLinearGroup.map (algebraMap E (P.adicCompletion E)) γ by
    obtain ⟨z, hz, h⟩ := h Q subset_rfl
    refine ⟨z, hz, fun P hP => ?_⟩
    obtain ⟨γ, hγ⟩ := h P hP
    exact ⟨γ, fun r s => congrArg (fun x : GL (Fin n) (P.adicCompletion E) => x.1 r s) hγ⟩
  intro S
  induction S using Finset.induction_on with
  | empty => exact fun _ => ⟨1, H.one_mem, fun P hP => absurd hP (Finset.notMem_empty _)⟩
  | insert P S hPS ih =>
    intro hS
    obtain ⟨z, hz, hzS⟩ := ih ((Finset.subset_insert _ _).trans hS)
    have hPQ : P ∈ Q := hS (Finset.mem_insert_self _ _)
    obtain ⟨N, hN⟩ := hH P hPQ
    obtain ⟨π, hπ⟩ := HeightOneSpectrum.valuation_exists_uniformizer (K := E) P
    obtain ⟨M, γ, hM1, -, hM3⟩ := OnePrime.exists_root_rat E P n m N hm (algebraMap E _ π) ((AdelicValuationDictionary.vAlg P π).trans hπ)
      (Matrix.GeneralLinearGroup.map (adAt F P) (g * z)) 1
    have hne : conjPrime₂ P ≠ P := fun e => hQ P hPQ (by rw [e]; exact hPQ)
    obtain ⟨w, hw, hw1, hw2⟩ := AdLift.exists_unitary hc hne M
    have hd : Deep P N w := ⟨hw1, fun r s => by rw [hw2]; exact hM1 r s⟩
    refine ⟨z * w ^ m, H.mul_mem hz (hN w hw hd), fun P' hP' => ?_⟩
    rw [← mul_assoc, map_mul, map_pow]
    rcases Finset.mem_insert.1 hP' with rfl | hP'S
    · have e : Matrix.GeneralLinearGroup.map (adAt F P') w = M := Units.ext (Matrix.ext hw2)
      rw [e]
      exact ⟨γ, (mul_one _).symm.trans hM3⟩
    · have e : Matrix.GeneralLinearGroup.map (adAt F P') w = 1 := Units.ext (Matrix.ext fun i j => by
        rw [Units.val_one, Matrix.one_apply]
        exact hw1 P' (fun e => hPS (e ▸ hP'S)) (fun e => hQ P hPQ (e ▸ hS (Finset.mem_insert_of_mem hP'S))) i j)
      rw [e, one_pow, mul_one]
      exact hzS P' hP'S
end GlobalTheory.AdForm.LevChiTop
