-- Prove2me | solution 1 for GroundTheory.Automorphic.IsExpLieAlgebra.integral_mul_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T14:58:01.077344+00:00
-- url     : https://prove2.me/submissions/f8a215d5-8be8-4701-b365-d3c16a367701

import Mathlib
import Definitions.hex_0c.hex_10.Def_GroundTheory_AutomorphicForms_GKModules_Garding
import Definitions.hex_34.hex_fd.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStableConv
import Definitions.hex_e0.hex_c0.Def_GroundTheory_AutomorphicForms_GKModules_KernelCalculus
import Theorems.hex_d6.hex_2f.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_integrable_mul_test

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic
open MeasureTheory Set Filter Topology Metric
open scoped ContDiff Manifold
set_option linter.unusedSectionVars false
variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] [FiniteDimensional ℝ 𝔸]
  {G : Subgroup 𝔸ˣ} {𝔤 : Submodule ℝ 𝔸}
open GroundTheory.Automorphic.IsExpLieAlgebra
variable (h : IsExpLieAlgebra G 𝔤)
variable [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
namespace GroundTheory.Automorphic.IsExpLieAlgebra
theorem _root_.solution {Ψ : G → ℂ} (hΨ : Continuous Ψ) {γ₁ γ₂ : G → ℂ}
    (h₁ : h.IsTestFunction γ₁) (h₂ : h.IsTestFunction γ₂) (g : G) :
    ∫ y, Ψ (g * y) * (γ₁ y + γ₂ y) ∂μ = ∫ y, Ψ (g * y) * γ₁ y ∂μ + ∫ y, Ψ (g * y) * γ₂ y ∂μ := by
  simp_rw [mul_add]
  exact integral_add (h.integrable_mul_test μ hΨ h₁ g) (h.integrable_mul_test μ hΨ h₂ g)
end GroundTheory.Automorphic.IsExpLieAlgebra
