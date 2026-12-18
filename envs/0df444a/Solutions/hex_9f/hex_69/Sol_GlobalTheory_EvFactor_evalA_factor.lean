-- Prove2me | solution 1 for GlobalTheory.EvFactor.evalA_factor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-18T03:12:02.767483+00:00
-- url     : https://prove2.me/submissions/17e6f211-6380-4a49-a299-24e00f0e7c1e

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e1.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlanePairRestriction
import Definitions.hex_78.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairDoubleDescentStatement
import Definitions.hex_31.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairDoubleDescentModelsStatement
import Definitions.hex_96.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianSignatureDropsByPlaneStatement
import Definitions.hex_2d.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TripleSmallerGeometryThetaCompat
import Theorems.hex_b4.hex_45.Thm_GlobalTheory_EvFactor_exists_isEv_plane
import Theorems.hex_ee.hex_20.Thm_GlobalTheory_EvFactor_resEtaPow_div
import Theorems.hex_ee.hex_5a.Thm_GlobalTheory_EvFactor_isHecke_div
import Theorems.hex_ff.hex_15.Thm_P2M_GlobalTheory_EvFactor_incM_one__0d294492bd86
import Theorems.hex_9e.hex_46.Thm_GlobalTheory_EvFactor_vecMulVec_mulVec_eq
import Theorems.hex_95.hex_d0.Thm_Formalism_CyclotomicNorms_Sqf_geo
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_b9.hex_84.Thm_Formalism_L2_Host_HChar_IsUnitary_inv
import Theorems.hex_6d.hex_1a.Thm_Formalism_L2_Host_HChar_LevelLe_inv
import Theorems.hex_9d.hex_77.Thm_Formalism_L2_Host_HChar_TrivOn_inv
import Theorems.hex_e5.hex_e8.Thm_Formalism_L2_Host_HChar_UnrAt_inv
import Theorems.hex_98.hex_ca.Thm_Formalism_SLP_P_base
import Theorems.hex_f5.hex_63.Thm_GlobalTheory_AbLaw_FromCube_weil
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_63.hex_b8.Thm_GlobalTheory_BesselChar_Unip_inv
import Theorems.hex_1e.hex_60.Thm_GlobalTheory_BigNZ_Fam_std
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_1c.hex_16.Thm_GlobalTheory_DoubleCosetComm_InDC_inv
import Theorems.hex_d1.hex_e7.Thm_GlobalTheory_HeckeGal_IsLAdicOf_inv
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at
import Theorems.hex_2a.hex_e6.Thm_GlobalTheory_LFun_UnrAt_inv
import Theorems.hex_ee.hex_9a.Thm_GlobalTheory_Mem_Chr_HChar_IsUnitary_inv
import Theorems.hex_44.hex_2b.Thm_GlobalTheory_Mem_Chr_HChar_LevelLe_inv
import Theorems.hex_c5.hex_c0.Thm_GlobalTheory_Mem_Chr_HChar_TrivOn_inv
import Theorems.hex_fa.hex_0b.Thm_GlobalTheory_Mem_Chr_HChar_UnrAt_inv
import Theorems.hex_b5.hex_44.Thm_GlobalTheory_MulPull_HasGen_inv
import Theorems.hex_e2.hex_f1.Thm_GlobalTheory_OddRank_vac
import Theorems.hex_88.hex_17.Thm_GlobalTheory_PairingLevels_Rep_inv
import Theorems.hex_71.hex_94.Thm_GlobalTheory_Phase_IsMu_inv
import Theorems.hex_44.hex_c2.Thm_GlobalTheory_Phase_Ph_inv
import Theorems.hex_19.hex_31.Thm_GlobalTheory_RatWeilOp_IsOp_maps
import Theorems.hex_b2.hex_34.Thm_GlobalTheory_SmGL_IsSmoothChar_inv
import Theorems.hex_dd.hex_f8.Thm_GlobalTheory_SplitChart_comp_apply
import Theorems.hex_26.hex_9e.Thm_GlobalTheory_SplitFlip_IsCoeffRing_inv
import Theorems.hex_d1.hex_14.Thm_GlobalTheory_SplitFlip_IsRightTranslationIsometric_inv
import Theorems.hex_2e.hex_43.Thm_GlobalTheory_SplitHecke_GInt_inv
import Theorems.hex_6f.hex_09.Thm_GlobalTheory_StepLaw_ResAt_inv
import Theorems.hex_c8.hex_62.Thm_GlobalTheory_StepLaw_UnrOff_inv
import Theorems.hex_1c.hex_57.Thm_GlobalTheory_T_hermitian_signature_drops_by_plane
import Theorems.hex_43.hex_61.Thm_GlobalTheory_T_pair_double_descent
import Theorems.hex_8a.hex_44.Thm_GlobalTheory_T_pair_double_descent_models
import Theorems.hex_0f.hex_78.Thm_GlobalTheory_ThK_Check_isHecke_div
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_3e.hex_b6.Thm_P2M_GlobalTheory_ArchUniq_Coord_incM_one__6e658920b2f8
import Theorems.hex_96.hex_ae.Thm_P2M_GlobalTheory_FinWeilO_IsLatRep_Heisenberg__2f799c0405e1
import Theorems.hex_94.hex_81.Thm_P2M_GlobalTheory_MixedLagrXW_incM_one__84568fef6e9e
import Theorems.hex_38.hex_e4.Thm_P2M_GlobalTheory_RatWeilOp_IsOp_Heisenberg__e8dced902021


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory.EvFactor
namespace GlobalTheory.EvFactor
theorem _root_.solution : GlobalTheory.ThK.KP → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (a b : ℕ) (G : Geo σ a (b + 2)) (G₁ : Geo σ a b) (H : Plane E (b + 2) b) (H' : Plane E (a + (b + 2)) (a + b)), CfgB B G G₁ H H' → ∀ (X : Chars F E) (om : Rep σ G.V G.W) (om' : Rep σ G.V' G.W) (om₁ : Rep σ G₁.V G₁.W) (om₁' : Rep σ G₁.V' G₁.W), IsTriple B G X om om' → IsTriple B G₁ X om₁ om₁' → ∀ (V₂ : Spc F E a) (n₁ : ℕ) (X₁ : Spc F E n₁) (H₀ : Plane E a n₁) (j₀ j₁ : ℕ) (M₂ : Model σ X₁ G₁.W) (e₂ : Fn F a (a + (b + 2)) →ₗ[ℂ] Fn F n₁ (a + b)), (reS G.V V₂).IsHerm σ B (a - G.p) G.p → H₀.IsAdapted σ B (reS G.V V₂) X₁ j₀ j₁ → M₂.IsGood B.ψ → IsEv B G.M M₂ H₀.ι H'.ι (isoA H₀ H') e₂ → ∀ ea : Fn F a (a + (b + 2)) →ₗ[ℂ] Fn F a (a + b), IsEv B G.M G₁.M 1 H'.ι (iso0 a H') ea → ∃ (eb : Fn F a (a + b) →ₗ[ℂ] Fn F n₁ (a + b)) (c : ℂ), IsEv B G₁.M M₂ H₀.ι 1 {u | ∃ z, u = Matrix.vecMulVec (incV F H₀.x) z} eb ∧ ∀ Ψ ∈ schA F (Fin a × Fin (a + (b + 2))), e₂ Ψ = c • eb (ea Ψ) := by
  intro hKP F E _ _ _ _ _ σ B a b G G₁ H H' cfg X om om' om₁ om₁' T T₁ V₂ n₁ X₁ H₀ j₀ j₁ M₂ e₂ hV₂ hH₀ hM₂ hev ea hea
  obtain ⟨p₁, q₁, V₁, V₁', W₁, M₁, M₁'⟩ := G₁
  have eV : V₁ = G.V := cfg.eV
  subst eV
  let M₀ : Model σ (reS G.V V₂) G.W := ⟨G.M.co, G.M.vac, G.M.μ, G.M.dom⟩
  let Ma : Model σ (reS G.V V₂) W₁ := ⟨M₁.co, M₁.vac, M₁.μ, M₁.dom⟩
  have hM₀ : M₀.IsGood B.ψ := ⟨T.geo.hM.rat, T.geo.hM.vac, T.geo.hM.std, T.geo.hM.haar, T.geo.hM.dom⟩
  have hMa : Ma.IsGood B.ψ := ⟨T₁.geo.hM.rat, T₁.geo.hM.vac, T₁.geo.hM.std, T₁.geo.hM.haar, T₁.geo.hM.dom⟩
  have hX₁ := GlobalTheory.T.hermitian_signature_drops_by_plane F E σ B T.base a n₁ (reS G.V V₂) X₁ H₀ j₀ j₁ _ _ hV₂ hH₀
  obtain ⟨eb, heb⟩ := exists_isEv_plane hKP.base Ma T.base hV₂ T₁.geo.hW hMa H₀ M₂ hX₁ hH₀ hM₂
  have heb' : IsEv B M₁ M₂ H₀.ι 1 {u | ∃ z, u = Matrix.vecMulVec (incV F H₀.x) z} eb :=
    ⟨heb.1, heb.2, heb.3, heb.4⟩
  have hev₀ : IsEv B M₀ M₂ H₀.ι H'.ι (isoA H₀ H') e₂ := ⟨hev.1, hev.2, hev.3, hev.4⟩
  have hea₀ : IsEv B M₀ Ma 1 H'.ι (iso0 a H') ea := ⟨hea.1, hea.2, hea.3, hea.4⟩
  have P : IsPair B M₀ X.β (X.β / X.α) om (a - G.p) G.p _ _ :=
    ⟨T.base, hV₂, T.geo.hW, hM₀, T.chars.heckeβ, isHecke_div T.chars.heckeβ T.chars.heckeα,
      T.chars.resβ, resEtaPow_div T.chars.resβ T.chars.resα, T.weil⟩
  have Pa : IsPair B Ma X.β (X.β / X.α) om₁ (a - G.p) G.p _ _ :=
    ⟨T₁.base, hV₂, T₁.geo.hW, hMa, T₁.chars.heckeβ, isHecke_div T₁.chars.heckeβ T₁.chars.heckeα,
      T₁.chars.resβ, resEtaPow_div T₁.chars.resβ T₁.chars.resα, T₁.weil⟩
  have hheis : ∀ (z : Matrix (Fin n₁) (Fin (a + b)) (AE F E)), ∀ Φ ∈ schA F (Fin a × Fin (a + (b + 2))),
      (eb ∘ₗ ea) (M₀.co.rho B.ψ (incM F H₀.ι * z * (incM F H'.ι)ᵀ) Φ) = M₂.co.rho B.ψ z ((eb ∘ₗ ea) Φ) := by
    intro z Φ hΦ
    show eb (ea (G.M.co.rho B.ψ (incM F H₀.ι * z * (incM F H'.ι)ᵀ) Φ)) = M₂.co.rho B.ψ z (eb (ea Φ))
    have h1 : incM F H₀.ι * z * (incM F H'.ι)ᵀ = incM F (1 : Matrix (Fin a) (Fin a) E) * (incM F H₀.ι * z) * (incM F H'.ι)ᵀ := by
      rw [incM_one', Matrix.one_mul]
    have h2 : incM F H₀.ι * z = incM F H₀.ι * z * (incM F (1 : Matrix (Fin (a + b)) (Fin (a + b)) E))ᵀ := by
      rw [incM_one', Matrix.transpose_one, Matrix.mul_one]
    rw [h1, hea.Heisenberg₂ _ Φ hΦ, h2, heb'.Heisenberg₂ z _ (hea.maps Φ hΦ)]
  have hinv : ∀ u ∈ isoA H₀ H', ∀ Φ ∈ schA F (Fin a × Fin (a + (b + 2))),
      (eb ∘ₗ ea) (M₀.co.rho B.ψ u Φ) = (eb ∘ₗ ea) Φ := by
    rintro u (hu | ⟨z, rfl⟩) Φ hΦ
    · show eb (ea (G.M.co.rho B.ψ u Φ)) = eb (ea Φ)
      rw [hea.inv u hu Φ hΦ]
    · show eb (ea (G.M.co.rho B.ψ _ Φ)) = eb (ea Φ)
      have h1 : Matrix.vecMulVec (incV F H₀.x) (incM F H'.ι *ᵥ z) =
          incM F (1 : Matrix (Fin a) (Fin a) E) * Matrix.vecMulVec (incV F H₀.x) z * (incM F H'.ι)ᵀ := by
        rw [incM_one', Matrix.one_mul, vecMulVec_mulVec_eq]
      rw [h1, hea.Heisenberg₂ _ Φ hΦ, heb'.inv _ ⟨z, rfl⟩ _ (hea.maps Φ hΦ)]
  obtain ⟨c, hc⟩ := GlobalTheory.T.pair_double_descent hKP.base F E σ B a (a + (b + 2)) n₁ (a + b) (reS G.V V₂) G.W X₁ W₁ M₀ X.β (X.β / X.α) om
    _ _ _ _ P H₀ H' j₀ j₁ a (a + b + 1) M₂ hH₀ cfg.hH' hM₂ e₂ hev₀ (eb ∘ₗ ea) hheis hinv
  obtain ⟨Φ₀, hΦ₀, hne⟩ := GlobalTheory.T.pair_double_descent_models hKP.base F E σ B a (a + (b + 2)) n₁ (a + b) (reS G.V V₂) G.W X₁ W₁ M₀ X.β (X.β / X.α) om
    _ _ _ _ P H₀ H' j₀ j₁ a (a + b + 1) Ma om₁ _ _ M₂ hH₀ cfg.hH' Pa hM₂ ea eb hea₀ heb
  have hc0 : c ≠ 0 := by
    rintro rfl
    apply hne
    have := hc Φ₀ hΦ₀
    rw [zero_smul] at this
    exact this
  refine ⟨eb, c⁻¹, heb', fun Ψ hΨ => ?_⟩
  have h := hc Ψ hΨ
  rw [LinearMap.comp_apply] at h
  rw [h, smul_smul, inv_mul_cancel₀ hc0, one_smul]
end GlobalTheory.EvFactor
