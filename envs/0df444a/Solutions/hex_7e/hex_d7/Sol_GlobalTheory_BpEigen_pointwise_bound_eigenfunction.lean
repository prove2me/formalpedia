-- Prove2me | solution 1 for GlobalTheory.BpEigen.pointwise_bound_eigenfunction
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-10T09:18:27.778419+00:00
-- url     : https://prove2.me/submissions/c61a3f13-9030-4105-8c93-96569052e989

import Mathlib
import Definitions.hex_03.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Jets_SupWOfSup
import Definitions.hex_d9.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_BesselIntegrals_BesselXiIntegrable
import Definitions.hex_0a.hex_0d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Cut_BPEq
import Definitions.hex_3f.hex_22.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutLimENF
import Definitions.hex_e5.hex_cb.Def_Formalism_HermitianCurvature_HerGenC
import Definitions.hex_07.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_TopDensityCutoffDominatedOfHCXiStatement
import Definitions.hex_a0.hex_98.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CapelliEigenfunctionPointwiseBoundOfDifferentTypStatement
import Definitions.hex_d2.hex_42.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CapelliEigenfunctionPointwiseBoundOfEqualTypesStatement
import Definitions.hex_cb.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_PointwiseBoundCapelliEigenfunction
import Theorems.hex_d7.hex_09.Thm_GlobalTheory_BpEigen_pointwise_bound_mono
import Theorems.hex_bd.hex_8d.Thm_Formalism_FourierDecayAlt_P_A6x7_Ind_key
import Theorems.hex_17.hex_74.Thm_Formalism_FourierDecayAlt_P_B2x9_key
import Theorems.hex_21.hex_75.Thm_Formalism_FourierDecayAlt_P_FourTermExpansion_key
import Theorems.hex_b9.hex_77.Thm_Formalism_FourierDecayAlt_P_LongWeylElement_key
import Theorems.hex_92.hex_47.Thm_Formalism_FourierDecayAlt_P_NFRadRedLocSec_key
import Theorems.hex_1d.hex_a0.Thm_Formalism_FourierDecayAlt_P_RankOneEmbeddings_In_key
import Theorems.hex_e3.hex_1d.Thm_Formalism_FourierDecayAlt_P_S3x8_key
import Theorems.hex_96.hex_47.Thm_Formalism_FourierDecayAlt_P_SingleEntryHermitianProducts_hX
import Theorems.hex_76.hex_bd.Thm_Formalism_FourierDecayAlt_P_StandardCharacterExists_key
import Theorems.hex_c5.hex_7d.Thm_Formalism_FourierDecayAlt_P_TLA_W4_key
import Theorems.hex_f2.hex_ab.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_key
import Theorems.hex_6a.hex_e2.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_Orb_key
import Theorems.hex_3b.hex_c3.Thm_Formalism_FourierDecayAlt_P_WordNormLpLemmas_key
import Theorems.hex_0b.hex_f6.Thm_Formalism_FourierDecayAlt_Q_QRR_lam
import Theorems.hex_35.hex_02.Thm_GlobalTheory_T_capelliEigenfunction_pointwiseBound_of_differentTypes
import Theorems.hex_61.hex_80.Thm_GlobalTheory_T_capelliEigenfunction_pointwiseBound_of_equalTypes
import Theorems.hex_b5.hex_09.Thm_GlobalTheory_T_topDensity_cutoff_dominated_of_HC_xi
import Theorems.hex_ad.hex_e3.Thm_PI_StabSplit_UnipW_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BpJoin Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP Formalism.FourierDecayAlt.P.CutBP2 Formalism.FourierDecayAlt.P.CutBPEq Formalism.QuantumDeterminants
open GlobalTheory GlobalTheory.BpEigen
namespace GlobalTheory.BpEigen
theorem _root_.solution : GlobalTheory.HCXi.BesselXiIntegrable → P5.ThmPActualCpt → ∀ C C₃ C₀ : ℝ, 0 ≤ C → 0 ≤ C₃ → 0 ≤ C₀ → ∃ C₄ Cc : ℝ, ∀ (P : M.Par) (Wp Wq : Type) [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq] (p : KB.Pl P Wp Wq) (f : B.Mat P.k P.r → (Wq →L[ℂ] Wp)) (b c A₀ : ℝ) (n₀ p₀ : ℕ) (lam lam' : Fin (2 * P.r + P.k + 1) → ℝ), StdNum C b c P lam → Cases P n₀ → 3 * (P.r + 1) ≤ 2 * p₀ → (p₀ : ℝ) ≤ C₀ * ((P.r : ℝ) + 1) ^ 2 → EigDec f A₀ lam' → Cc * ((P.r : ℝ) + 1) ^ 4 * (((3 * (P.r + 1) : ℕ) : ℝ) * (2 * (P.r : ℝ) + P.k + 1) ^ 2 + (2 * (P.r : ℝ) + P.k + 1) ^ 3) ≤ A₀ - (((2 * P.r + 2) * p₀ + n₀ * (P.r + 1) : ℕ) : ℝ) → (∀ s, |lam' s - lam s| + (((2 * P.r + 2) * p₀ + n₀ * (P.r + 1) : ℕ) : ℝ) ≤ c - 1) → TBB.RegularityBoundBigCell p f b C₃ (2 * p₀ + n₀) → TBB.ThmBpAt p f b C₄ n₀ p₀ := by
  intro hX hP C C₃ C₀ hC hC₃ hC₀
  have hN := GlobalTheory.T.topDensity_cutoff_dominated_of_HC_xi hX
  obtain ⟨D₁, E₁, h₁⟩ := GlobalTheory.T.capelliEigenfunction_pointwiseBound_of_differentTypes hX hP hN C C₃ C₀ hC hC₃ hC₀
  obtain ⟨D₂, E₂, h₂⟩ := GlobalTheory.T.capelliEigenfunction_pointwiseBound_of_equalTypes hX hP hN C C₃ C₀ hC hC₃ hC₀
  refine ⟨max D₁ D₂, max E₁ E₂, ?_⟩
  intro P Wp Wq _ _ _ _ _ _ p f b c A₀ n₀ p₀ lam lam' hS hc h3 hp hE hA hl hR
  have key : ∀ E : ℝ, E ≤ max E₁ E₂ → E * ((P.r : ℝ) + 1) ^ 4 * (((3 * (P.r + 1) : ℕ) : ℝ) * (2 * (P.r : ℝ) + P.k + 1) ^ 2 + (2 * (P.r : ℝ) + P.k + 1) ^ 3) ≤ A₀ - (((2 * P.r + 2) * p₀ + n₀ * (P.r + 1) : ℕ) : ℝ) := by
    intro E hE'
    refine le_trans ?_ hA
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hE' (by positivity)) (by positivity)
  rcases hc with hc | hc
  · have hb : 1 ≤ b := by
      obtain ⟨-, l, hl', -⟩ := hc
      obtain ⟨a1, a2, -⟩ := hS.1 l hl'
      linarith
    exact pointwise_bound_mono hb (le_max_left _ _)
      (h₁ P Wp Wq p f b c A₀ n₀ p₀ lam lam' hS hc h3 hp hE (key _ (le_max_left _ _)) hl hR)
  · have hb : 1 ≤ b := by
      obtain ⟨-, -, l, hl1, hl2, -⟩ := hc
      obtain ⟨a1, a2, -⟩ := hS.1 l (Finset.mem_Icc.2 ⟨hl1, hl2.le⟩)
      linarith
    exact pointwise_bound_mono hb (le_max_right _ _)
      (h₂ P Wp Wq p f b c A₀ n₀ p₀ lam lam' hS hc h3 hp hE (key _ (le_max_right _ _)) hl hR)
end GlobalTheory.BpEigen
