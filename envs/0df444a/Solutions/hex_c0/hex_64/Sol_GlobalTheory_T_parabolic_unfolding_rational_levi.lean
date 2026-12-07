-- Prove2me | solution 1 for GlobalTheory.T.parabolic_unfolding_rational_levi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:16:25.240559+00:00
-- url     : https://prove2.me/submissions/35e79beb-2193-48c1-8b0b-38c6432ad986

import Mathlib
import Definitions.hex_6d.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ParabolicUnfoldingRationalLevi
import Mathlib
import Definitions.hex_11.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiffsZeroOfLev
import Definitions.hex_77.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermUnipotentIntegral
import Definitions.hex_c7.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ParabolicUnfoldingRationalLeviStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_48.hex_20.Thm_GlobalTheory_UnipCTLevi_constantTerm_levi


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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB
open GlobalTheory.Doubling (absE)
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E)
    (n n₁ : ℕ) (Y : Spc F E n) (Y₁ : Spc F E n₁) (H : Plane E n n₁) (f : UA σ Y.J → ℂ),
    (∀ γ ∈ ratU σ Y.J, ∀ x, f (γ * x) = f x) → ∀ (γ : UA σ Y₁.J) (m₀ : UA σ Y.J), m₀ ∈ ratU σ Y.J →
    IsLevi (W₁ := Y₁) H 1 γ m₀ → ∀ (μ : Measure (unip σ Y H)) (𝓕 : Set (unip σ Y H)), μ.IsHaarMeasure →
    IsFundamentalDomain ((ratU σ Y.J).subgroupOf (unip σ Y H)) 𝓕 μ → μ 𝓕 = 1 →
    ∀ x, ∫ u in 𝓕, f (u.1 * (m₀ * x)) ∂μ = ∫ u in 𝓕, f (u.1 * x) ∂μ := by
  first | exact @GlobalTheory.UnipCTLevi.constantTerm_levi | exact GlobalTheory.UnipCTLevi.constantTerm_levi | (intros; apply GlobalTheory.UnipCTLevi.constantTerm_levi <;> assumption)
end _root_.GlobalTheory.T
