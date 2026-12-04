-- Prove2me | solution 1 for GlobalTheory.JR.WeilQuad.stableGauss_sq_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T10:16:33.856018+00:00
-- url     : https://prove2.me/submissions/6a1675cd-6155-41fc-9488-faab0fe1efbc

import Mathlib
import Definitions.hex_6c.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsStableGauss
import Definitions.hex_fa.hex_13.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_StableQuadraticGaussNegOneEqOneStatement
import Definitions.hex_5b.hex_01.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EtaleTraceAddCharNormEqOneNearZeroStatement
import Definitions.hex_07.hex_48.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsLargeCompactOpenSubgroupWithSmallDualStatement
import Definitions.hex_a3.hex_35.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaussIntegralOneMulGaussIntegralNegOneEqOneStatement
import Definitions.hex_6c.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_StableQuadraticGaussIntegralSqEqOne
import Theorems.hex_da.hex_8a.Thm_GlobalTheory_T_etaleTraceAddChar_norm_eq_one_near_zero
import Theorems.hex_26.hex_aa.Thm_GlobalTheory_T_exists_large_compactOpen_subgroup_with_small_dual
import Theorems.hex_d8.hex_85.Thm_GlobalTheory_T_gaussIntegral_one_mul_gaussIntegral_neg_one_eq_one
import Theorems.hex_de.hex_82.Thm_GlobalTheory_T_stableQuadraticGauss_neg_one_eq_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.JR GlobalTheory.JR.WeilQuad Matrix MeasureTheory Filter Topology
noncomputable section
open GlobalTheory GlobalTheory.JR GlobalTheory.JR.WeilQuad
namespace GlobalTheory.JR.WeilQuad
theorem _root_.solution : ∀ (F E : Type) [NontriviallyNormedField F] [NontriviallyNormedField E]
    [NormedAlgebra F E] [StarRing E] [Unram F E] (A : Et F E) (ψ : AddChar F ℂ) (x : A.Kˣ) (μ : Measure A.L)
    (ω : A.K → ℂ), Hyp A ψ x μ ω → ∀ G₁ : ℂ, IsStableGauss A ψ x μ 1 G₁ → G₁ ^ 2 = 1 := by
  intro F E _ _ _ _ _ A ψ x μ ω hH G₁ hG
  have hG' := GlobalTheory.T.stableQuadraticGauss_neg_one_eq_one F E A ψ x μ ω hH G₁ hG
  obtain ⟨Λ₀, -, hc₀, h₀⟩ := hG
  obtain ⟨Λ₁, -, hc₁, h₁⟩ := hG'
  obtain ⟨Λ, ho, hc, hsub, hperp, hV⟩ := GlobalTheory.T.exists_large_compactOpen_subgroup_with_small_dual F E A ψ x μ ω hH ((Λ₀ : Set A.L) ∪ Λ₁) (hc₀.union hc₁)
    _ (GlobalTheory.T.etaleTraceAddChar_norm_eq_one_near_zero F E A ψ x μ ω hH)
  have e0 := h₀ Λ ho hc (fun y hy => hsub (Or.inl hy))
  have e1 := h₁ Λ ho hc (fun y hy => hsub (Or.inr hy))
  have hp := GlobalTheory.T.gaussIntegral_one_mul_gaussIntegral_neg_one_eq_one F E A ψ x μ ω hH Λ ho hc hperp (fun y hy => hV hy)
  rw [e0, e1] at hp
  rw [sq]; exact hp
end GlobalTheory.JR.WeilQuad
