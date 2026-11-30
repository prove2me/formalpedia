-- Prove2me | solution 1 for GroundTheory.Automorphic.Sobolev.smulLeft_comm_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T13:41:30.597641+00:00
-- url     : https://prove2.me/submissions/5bec8db9-2d9d-4f8f-aa44-10cc32dfc892

import Mathlib
import Definitions.hex_32.hex_b8.Def_GroundTheory_AutomorphicForms_PartialDifferential_EllipticSolutions
import Definitions.hex_df.hex_1b.Def_GroundTheory_AutomorphicForms_PartialDifferential_EllipticParametrix
import Theorems.hex_6a.hex_61.Thm_GroundTheory_Automorphic_Sobolev_isLocal_comm
import Theorems.hex_e1.hex_4e.Thm_GroundTheory_Automorphic_Sobolev_isVanishingOn_neg
import Theorems.hex_85.hex_e0.Thm_GroundTheory_Automorphic_Sobolev_isVanishingOn_smulLeftCLM_sub
import Theorems.hex_9f.hex_11.Thm_GroundTheory_Automorphic_Sobolev_smulLeftCLM_eq_zero_of_isVanishingOn


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.Sobolev
open TemperedDistribution MeasureTheory FourierTransform LineDeriv
open scoped SchwartzMap ENNReal ContDiff
noncomputable section
set_option linter.unusedSectionVars false
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
namespace GroundTheory.Automorphic.Sobolev
theorem _root_.solution {T : 𝓢'(E, ℂ) →L[ℂ] 𝓢'(E, ℂ)} (hT : IsLocal T) (θ : 𝓢(E, ℂ))
    {ψ ψ₁ : 𝓢(E, ℂ)} {V : Set E} (hV : IsOpen V) (hψ₁ : ∀ x ∈ V, ψ₁ x = 1)
    (hψ : tsupport (ψ : E → ℂ) ⊆ V) (u : 𝓢'(E, ℂ)) :
    smulLeftCLM ℂ (ψ : E → ℂ) (comm T θ u) =
      smulLeftCLM ℂ (ψ : E → ℂ) (comm T θ (smulLeftCLM ℂ (ψ₁ : E → ℂ) u)) := by
  have hz : Distribution.IsVanishingOn (u - smulLeftCLM ℂ (ψ₁ : E → ℂ) u) V := by
    have h2 := isVanishingOn_neg (isVanishingOn_smulLeftCLM_sub ψ₁.hasTemperateGrowth hψ₁ u)
    rwa [neg_sub] at h2
  have hc : Distribution.IsVanishingOn (comm T θ (u - smulLeftCLM ℂ (ψ₁ : E → ℂ) u)) V :=
    isLocal_comm hT θ V hV _ hz
  have h0 := smulLeftCLM_eq_zero_of_isVanishingOn ψ.hasTemperateGrowth hc hψ
  rw [map_sub, map_sub, sub_eq_zero] at h0
  exact h0
end GroundTheory.Automorphic.Sobolev
