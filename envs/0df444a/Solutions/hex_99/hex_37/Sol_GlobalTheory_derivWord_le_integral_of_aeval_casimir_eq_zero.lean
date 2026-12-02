-- Prove2me | solution 1 for GlobalTheory.derivWord_le_integral_of_aeval_casimir_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T09:40:26.368147+00:00
-- url     : https://prove2.me/submissions/2b63f984-c6e8-4da3-8c0f-f9496463f691

import Mathlib
import Definitions.hex_1d.hex_0f.Def_GroundTheory_AutomorphicForms_GKModules_Casimir
import Definitions.hex_26.hex_af.Def_GroundTheory_AutomorphicForms_HarishChandraRegularity_ExpHaar
import Definitions.hex_81.hex_56.Def_GroundTheory_AutomorphicForms_HarishChandraInvariance_Compact
import Definitions.hex_47.hex_d4.Def_GroundTheory_AutomorphicForms_DixmierMalliavin
import Definitions.hex_16.hex_b9.Def_GroundTheory_AutomorphicForms_GKModules_ParametricIntegral
import Definitions.hex_e4.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsInteriorEstimateDerivWordPolyLaplacianStatement
import Definitions.hex_51.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SetIntegralNormProdExpMulLeHaarStatement
import Definitions.hex_f5.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeftSmoothingProdExpSmoothCommuteStatement
import Definitions.hex_b6.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSobolevRepresentationProdExpStatement
import Definitions.hex_15.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DerivWordLeIntegralOfAevalCasimirEqZero
import Theorems.hex_64.hex_5a.Thm_GlobalTheory_DerivBoundIntegral_coe_wordEnd
import Theorems.hex_45.hex_e1.Thm_GlobalTheory_DerivBoundIntegral_wordEnd_mem
import Theorems.hex_fe.hex_b1.Thm_GlobalTheory_T_exists_interior_estimate_deriv_word_polyLaplacian
import Theorems.hex_00.hex_9c.Thm_GlobalTheory_T_exists_setIntegral_norm_prodExp_mul_le_haar
import Theorems.hex_19.hex_6c.Thm_GlobalTheory_T_leftSmoothing_prodExp_smooth_commute
import Theorems.hex_80.hex_04.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_AdL_apply
import Theorems.hex_86.hex_49.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_Ad_one
import Theorems.hex_61.hex_e2.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_Ad
import Theorems.hex_df.hex_e1.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_bracket
import Theorems.hex_0a.hex_b2.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_rightDerivEnd
import Theorems.hex_52.hex_ca.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_rightTranslateEnd
import Theorems.hex_98.hex_19.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_continuous_prodExp
import Theorems.hex_b4.hex_f8.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_derivLie_apply
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
import Theorems.hex_f7.hex_5f.Thm_GroundTheory_Automorphic_UnitaryRep_coe_restrict_apply
import Theorems.hex_79.hex_6f.Thm_GroundTheory_Automorphic_conjCME_apply
import Theorems.hex_b1.hex_f5.Thm_P2M_GlobalTheory_T_exists_sobolev_representation_prodExp__478ce11e1a4a
import Theorems.hex_4f.hex_fd.Thm_P2M_GroundTheory_Automorphic_IsExpLieAlgebra_rightUAction___d9062316eb7b
import Theorems.hex_59.hex_ff.Thm_P2M_GroundTheory_Automorphic_IsExpLieAlgebra_uAction___195cbae0e32a
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.AdL_apply
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.Ad_one
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.coe_Ad
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.coe_bracket
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.coe_rightDerivEnd
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.coe_rightTranslateEnd
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.derivLie_apply
attribute [local simp] GroundTheory.Automorphic.UnitaryRep.coe_restrict_apply
attribute [local simp] GroundTheory.Automorphic.conjCME_apply
attribute [local simp] P2M_GroundTheory_Automorphic_IsExpLieAlgebra_rightUAction___d9062316eb7b
attribute [local simp] P2M_GroundTheory_Automorphic_IsExpLieAlgebra_uAction___195cbae0e32a



set_option autoImplicit false
open MeasureTheory GroundTheory.Automorphic
open scoped ContDiff
open GlobalTheory
open GlobalTheory.DerivBoundIntegral
namespace GlobalTheory
theorem _root_.solution :
    ∀ (𝔸 : Type) [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] [FiniteDimensional ℝ 𝔸] (G : Subgroup 𝔸ˣ) (𝔤 : Submodule ℝ 𝔸) (h : IsExpLieAlgebra G 𝔤) (d : ℕ) (b : Module.Basis (Fin d) ℝ 𝔤) (P : Polynomial ℂ), P.Monic → ∀ [MeasurableSpace G] [BorelSpace G] (μ : Measure G), μ.IsHaarMeasure → ∃ K : Set G, IsCompact K ∧ ∀ l : List 𝔤, ∃ C : ℝ, ∀ f : h.smoothFuns (F := ℂ), Polynomial.aeval (∑ i, h.rightDerivEnd (F := ℂ) (b i) * h.rightDerivEnd (F := ℂ) (b i)) P f = 0 → ‖l.foldr h.rightDeriv (f : G → ℂ) 1‖ ≤ C * ∫ x in K, ‖(f : G → ℂ) x‖ ∂μ := by
  intro 𝔸 _ _ _ _ G 𝔤 h d b P hP _ _ μ hμ
  obtain ⟨Kc, hKc, hD⟩ := GlobalTheory.T.exists_interior_estimate_deriv_word_polyLaplacian 𝔸 G 𝔤 h d b P hP
  obtain ⟨ρ, hρ, hH⟩ := GlobalTheory.T.exists_setIntegral_norm_prodExp_mul_le_haar 𝔸 G 𝔤 h d b μ hμ
  obtain ⟨C₀, K, hC₀, hK, hHK⟩ := hH Kc hKc
  obtain ⟨N, lw, κ, hκ, hrep⟩ := GlobalTheory.T.exists_sobolev_representation_prodExp' 𝔸 G 𝔤 h ρ hρ d (⇑b)
  refine ⟨K, hK, fun l => ?_⟩
  have hS : ∀ i, ∃ S : ℝ, 0 ≤ S ∧ ∀ t, ‖κ i t‖ ≤ S := by
    intro i
    have hcs : HasCompactSupport (κ i) :=
      (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) (hκ i).2
    obtain ⟨S, hS⟩ := (hκ i).1.bounded_above_of_compact_support hcs
    exact ⟨max S 0, le_max_right _ _, fun t => (hS t).trans (le_max_left _ _)⟩
  choose S hS0 hS using hS
  choose C hC0 hC using fun i => hD (lw i ++ l)
  set Δ := ∑ i, h.rightDerivEnd (F := ℂ) (b i) * h.rightDerivEnd (F := ℂ) (b i) with hΔ
  set A := Algebra.adjoin ℂ (Set.range (h.rightDerivEnd (F := ℂ))) with hA
  have hΔmem : Δ ∈ A := Subalgebra.sum_mem _ fun i _ =>
    Subalgebra.mul_mem _ (Algebra.subset_adjoin ⟨b i, rfl⟩) (Algebra.subset_adjoin ⟨b i, rfl⟩)
  have hPmem : Polynomial.aeval Δ P ∈ A := by
    have := Polynomial.aeval_algHom_apply A.val (⟨Δ, hΔmem⟩ : A) P
    simp only [Subalgebra.coe_val] at this
    rw [this]
    exact (Polynomial.aeval (⟨Δ, hΔmem⟩ : A) P).2
  refine ⟨∑ i, C i * (S i * C₀), fun f hf => ?_⟩
  set I := ∫ x in K, ‖(f : G → ℂ) x‖ ∂μ with hI
  have hfc : Continuous (f : G → ℂ) := by
    letI := h.chartedSpace
    exact ContMDiff.continuous f.2

  have hFs : h.IsSmoothFun ((wordEnd h l f : h.smoothFuns (F := ℂ)) : G → ℂ) := (wordEnd h l f).2
  have hrep1 := hrep _ hFs 1
  simp only [coe_wordEnd] at hrep1
  rw [hrep1]
  have hterm : ∀ i, ‖∫ t, κ i t * (lw i).foldr h.rightDeriv (l.foldr h.rightDeriv (f : G → ℂ))
      (1 * h.prodExp (⇑b) t)‖ ≤ C i * (S i * C₀) * I := by
    intro i
    obtain ⟨v, hv, hTv⟩ := GlobalTheory.T.leftSmoothing_prodExp_smooth_commute 𝔸 G 𝔤 h d (⇑b) (κ i) (hκ i).1
      ((isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) (hκ i).2) f
    have hkill : Polynomial.aeval Δ P v = 0 := by
      apply Subtype.ext
      funext y
      rw [hTv _ hPmem y, hf]
      simp
    have heq : ∫ t, κ i t * (lw i).foldr h.rightDeriv (l.foldr h.rightDeriv (f : G → ℂ))
        (1 * h.prodExp (⇑b) t) = (lw i ++ l).foldr h.rightDeriv (v : G → ℂ) 1 := by
      have e1 := hTv _ (wordEnd_mem h (lw i ++ l)) 1
      simp only [coe_wordEnd] at e1
      rw [e1]
      simp [List.foldr_append]
    rw [heq]
    have hvb : ∀ y ∈ Kc, ‖(v : G → ℂ) (1 * y)‖ ≤ S i * C₀ * I := by
      intro y hy
      rw [one_mul, hv y]
      have hcont : Continuous fun t : Fin d → ℝ => ‖(f : G → ℂ) (h.prodExp (⇑b) t * y)‖ :=
        (hfc.comp ((h.continuous_prodExp (⇑b)).mul continuous_const)).norm
      calc ‖∫ t, κ i t * (f : G → ℂ) (h.prodExp (⇑b) t * y)‖
          ≤ ∫ t, ‖κ i t * (f : G → ℂ) (h.prodExp (⇑b) t * y)‖ := norm_integral_le_integral_norm _
        _ = ∫ t in Metric.closedBall (0 : Fin d → ℝ) ρ,
              ‖κ i t * (f : G → ℂ) (h.prodExp (⇑b) t * y)‖ := by
            symm
            apply setIntegral_eq_integral_of_forall_compl_eq_zero
            intro t ht
            have : κ i t = 0 := image_eq_zero_of_notMem_tsupport fun h' => ht ((hκ i).2 h')
            simp [this]
        _ ≤ ∫ t in Metric.closedBall (0 : Fin d → ℝ) ρ,
              S i * ‖(f : G → ℂ) (h.prodExp (⇑b) t * y)‖ := by
            apply integral_mono_of_nonneg
            · exact Filter.Eventually.of_forall fun t => norm_nonneg _
            · exact (continuous_const.mul hcont).continuousOn.integrableOn_compact
                (isCompact_closedBall _ _)
            · refine Filter.Eventually.of_forall fun t => ?_
              simp only [norm_mul]
              exact mul_le_mul_of_nonneg_right (hS i t) (norm_nonneg _)
        _ = S i * ∫ t in Metric.closedBall (0 : Fin d → ℝ) ρ,
              ‖(f : G → ℂ) (h.prodExp (⇑b) t * y)‖ := integral_const_mul _ _
        _ ≤ S i * (C₀ * I) := mul_le_mul_of_nonneg_left (hHK _ hfc y hy) (hS0 i)
        _ = S i * C₀ * I := by ring
    have := hC i v hkill 1 (S i * C₀ * I) hvb
    calc _ ≤ C i * (S i * C₀ * I) := this
      _ = _ := by ring
  calc ‖∑ i, ∫ t, κ i t * (lw i).foldr h.rightDeriv (l.foldr h.rightDeriv (f : G → ℂ))
        (1 * h.prodExp (⇑b) t)‖
      ≤ ∑ i, ‖∫ t, κ i t * (lw i).foldr h.rightDeriv (l.foldr h.rightDeriv (f : G → ℂ))
        (1 * h.prodExp (⇑b) t)‖ := norm_sum_le _ _
    _ ≤ ∑ i, C i * (S i * C₀) * I := Finset.sum_le_sum fun i _ => hterm i
    _ = (∑ i, C i * (S i * C₀)) * I := (Finset.sum_mul _ _ _).symm
end GlobalTheory
