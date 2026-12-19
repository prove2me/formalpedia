-- Prove2me | solution 1 for GlobalTheory.ThKLiftVLower.lower
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-18T15:48:36.25201+00:00
-- url     : https://prove2.me/submissions/13bf8c83-bd7f-466f-a215-97555f3c251a

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_11.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiffsZeroOfLev
import Definitions.hex_fa.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RankEqCardIffExistsFrameMatrixFirstColumnBlock
import Definitions.hex_36.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DefiniteAdaptedPlaneThetaReduction
import Definitions.hex_98.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusUnitaryCharUniqueStatement
import Definitions.hex_ca.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedDiffsRapidDecayStatement
import Definitions.hex_9b.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedAdaptedPlaneEstimate
import Theorems.hex_95.hex_d0.Thm_Formalism_CyclotomicNorms_Sqf_geo
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_1b.hex_73.Thm_Formalism_FourierDecayAlt_P_MAx1_form
import Theorems.hex_9f.hex_d7.Thm_Formalism_FourierDecayAlt_P_Mx2_form
import Theorems.hex_79.hex_62.Thm_Formalism_FourierDecayAlt_P_RecText_geo
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_0a.hex_53.Thm_GlobalTheory_ConeMeasV_polData_le_schA
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_a9.hex_93.Thm_GlobalTheory_Orb_exists_isUnif
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_ec.hex_49.Thm_GlobalTheory_SplitFlip_exists_isUnif
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_a8.hex_16.Thm_GlobalTheory_T_frobenius_unitary_char_unique
import Theorems.hex_2c.hex_53.Thm_GlobalTheory_T_matched_diffs_rapid_decay
import Theorems.hex_01.hex_7c.Thm_GlobalTheory_ThKRatInv_polData_le_schA
import Theorems.hex_4f.hex_e9.Thm_GlobalTheory_ThK_LeftInvV_polData_le_schA
import Theorems.hex_56.hex_cc.Thm_GlobalTheory_ThK_LiftContA_sum_pure_mem_polData
import Theorems.hex_f8.hex_4c.Thm_GlobalTheory_ThK_SqIntCont_polData_le_schA
import Theorems.hex_f0.hex_09.Thm_GlobalTheory_ThetaIntCont_polData_le_schA
import Theorems.hex_b2.hex_cd.Thm_GlobalTheory_ThetaIntegralLine_polData_le_schA
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
import Theorems.hex_90.hex_37.Thm_PI_UnitaryGroupMassFormula_QmBorderFull_Four_triple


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
open GlobalTheory.ThK.DescB
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.ThKLiftVLower
namespace GlobalTheory.ThKLiftVLower
theorem _root_.solution : GlobalTheory.ThK.KP → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (a a' : ℕ) (G : Geo σ a a') (X : Chars F E)
    (om : Rep σ G.V G.W) (om' : Rep σ G.V' G.W) (R : RealMaps F a a') (Rf : FinMaps F a a'), IsMatched B G X om om' R Rf → G.q = 0 → 1 ≤ G.p →
    ∀ (d₁ : ℕ) (W₁ : Spc F E d₁) (H' : Plane E (a + a') d₁) (i₀ i₁ : ℕ), H'.IsAdapted σ B G.W W₁ i₀ i₁ → ∀ c : ℂ,
      ∀ Φ, ∀ Φ' ∈ G.M'.So B.ψ B.τ₁, PolMatch B G X R Rf Φ Φ' →
      IsCT H' (fun h => G.M.I om Φ h - c * G.M'.I om' Φ' h) 0 →
      (∀ N : ℕ, ∃ C : ℝ, ∀ h, ‖G.M.I om Φ h - c * G.M'.I om' Φ' h‖ * (qht h : ℝ) ^ N ≤ C) →
      ∀ Φ₁, ∀ Φ₁' ∈ G.M'.So B.ψ B.τ₁, PolMatch B G X R Rf Φ₁ Φ₁' →
      ∀ (μ : Measure (UA σ G.W.J)) (𝓕 : Set (UA σ G.W.J)), μ.IsHaarMeasure → IsFundamentalDomain (ratU σ G.W.J) 𝓕 μ →
      ∀ (d₂ : ℕ) (H : Plane E a d₂), (d₂ + 2 = a ∧ form σ G.V.J H.x H.x = 0 ∧ form σ G.V.J H.y H.y = 0 ∧ form σ G.V.J H.x H.y = 1 ∧
          (∀ u, form σ G.V.J (H.ι *ᵥ u) H.x = 0 ∧ form σ G.V.J (H.ι *ᵥ u) H.y = 0) ∧ Function.Injective H.ι.mulVec) →
        ∀ (V₁ : Spc F E d₂) (M₁ : Model σ V₁ G.W) (e : Fn F a (a + a') →ₗ[ℂ] Fn F d₂ (a + a')),
          V₁.J = H.ιᵀ * G.V.J * H.ι.map σ → M₁.IsGood B.ψ →
          IsEv B G.M M₁ H.ι 1 {u | ∃ z, u = Matrix.vecMulVec (incV F H.x) z} e →
          ∀ g : UA σ G.V.J, ∫ h in 𝓕, (G.M.I om Φ h - c * G.M'.I om' Φ' h) * (starRingEnd ℂ) (thetaSum F (e (om (g, h) Φ₁))) ∂μ = 0 := by
  intro hKP F E _ _ _ _ _ σ B a a' G X om om' R Rf hM hq hp d₁ W₁ H' i₀ i₁ hH' c Φ Φ' hΦ' hPM hct hdec Φ₁ Φ₁' hΦ₁' hPM₁ μ 𝓕 hμ h𝓕 d₂ H hH V₁ M₁ e hV₁ hM₁ hev g
  have hS₁ : Φ₁ ∈ schA F (Fin a × Fin (a + a')) := by
    obtain ⟨T, -, m, m', u, φ, u', φ', hu, -, rfl, -⟩ := hPM₁
    exact GlobalTheory.ThK.SqIntCont.polData_le_schA hM.triple.geo.hM (GlobalTheory.ThK.LiftContA.sum_pure_mem_polData G.M T u φ hu)
  have hf : (fun h => G.M.I om Φ h - c * G.M'.I om' Φ' h) ∈ Diffs B G X om om' R Rf c :=
    Submodule.subset_span ⟨Φ, Φ', hΦ', hPM, rfl⟩
  by_contra hne
  obtain ⟨ν₀, β₀, ℓ, ψv, Bf, s1, u1, s2, u2, hnr, hℓ, hψc, hψ1, hBf, h1, h2, h3⟩ :=
    GlobalTheory.T.matched_diffs_rapid_decay hKP F E σ B a a' G X om om' R Rf hM c _ hf hdec d₂ H hH V₁ M₁ e hV₁ hM₁ hev μ 𝓕 hμ h𝓕 g Φ₁ hS₁ hne
  exact hBf (GlobalTheory.T.frobenius_unitary_char_unique (Fv F B.v₁) a a' ν₀ β₀ (unifAt B.v₁) (GlobalTheory.SplitFlip.exists_isUnif (k := Fv F B.v₁)).choose_spec
    s1 u1 s2 u2 hnr ℓ hℓ ψv hψc hψ1 Bf h1 h2 h3)
end GlobalTheory.ThKLiftVLower
