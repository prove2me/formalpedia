-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.BmuAdapt.exists_move
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T12:33:55.79919+00:00
-- url     : https://prove2.me/submissions/69e16d1e-4738-4c1a-bd11-d37e0176e4f8

import Mathlib
import Definitions.hex_1e.hex_e7.Def_CompanionTheory_AutomorphicTheory_BesselOrbitBounds_BesselMapUniqueness_BesselMapUniqGap
import Definitions.hex_f9.hex_c7.Def_CompanionTheory_HarishChandraModules_BesselParameterIntegrals_SmoothCyclicVectors_SmoothCyc
import Definitions.hex_a7.hex_ec.Def_CompanionTheory_HarishChandraModules_BesselParameterIntegrals_SmoothCyclicVectors_PhMeas
import Definitions.hex_95.hex_20.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AdmissibleSmoothVectors_IwaCore
import Definitions.hex_6e.hex_85.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_AdaptExists
import Theorems.hex_26.hex_2d.Thm_GlobalTheory_CompanionTheory_BmuAdapt_herm_neg_left
import Theorems.hex_bb.hex_f1.Thm_GlobalTheory_CompanionTheory_BmuAdapt_herm_neg_right
import Theorems.hex_20.hex_e7.Thm_GlobalTheory_CompanionTheory_BmuAdapt_exists_refl
import Theorems.hex_ec.hex_b1.Thm_CompanionTheory_D_Upq_Sm_IsSm_apply
import Theorems.hex_a9.hex_eb.Thm_CompanionTheory_D_gk_admitted_CholeskyDecomposition_Adapted_herm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.QuantumDeterminants CompanionTheory.D.Upq.Sm CompanionTheory.Bmu
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BmuAdapt
variable {ι : Type*} [Fintype ι]
variable [DecidableEq ι]
namespace GlobalTheory.CompanionTheory.BmuAdapt
theorem _root_.solution {H : Matrix ι ι ℂ} (hH : Hᴴ = H) (u z : ι → ℂ) (huz : herm H u u = herm H z z)
    (h0 : herm H u u ≠ 0) :
    ∃ γ : Matrix ι ι ℂ, γᴴ * H * γ = H ∧ γ *ᵥ u = z ∧
      ∀ x, herm H x u = 0 → herm H x z = 0 → γ *ᵥ x = x := by
  by_cases hc : herm H u u - herm H u z = 0
  · obtain ⟨γ₁, a1, b1, c1⟩ := exists_refl hH u (-u) (by rw [herm_neg_left, herm_neg_right, neg_neg])
      (by rw [herm_neg_right]; intro h; apply h0; linear_combination h / 2)
    obtain ⟨γ₂, a2, b2, c2⟩ := exists_refl hH (-u) z (by rw [herm_neg_left, herm_neg_right, neg_neg, huz])
      (by
        rw [herm_neg_left, herm_neg_left, herm_neg_right]; intro h; apply h0
        linear_combination h / 2 + hc / 2)
    refine ⟨γ₂ * γ₁, ?_, ?_, ?_⟩
    · rw [conjTranspose_mul]
      calc γ₁ᴴ * γ₂ᴴ * H * (γ₂ * γ₁) = γ₁ᴴ * (γ₂ᴴ * H * γ₂) * γ₁ := by simp only [Matrix.mul_assoc]
        _ = H := by rw [a2, a1]
    · rw [← mulVec_mulVec, b1, b2]
    · intro x h1 h2
      rw [← mulVec_mulVec, c1 x h1 (by rw [herm_neg_right, h1, neg_zero]),
        c2 x (by rw [herm_neg_right, h1, neg_zero]) h2]
  · exact exists_refl hH u z huz hc
end GlobalTheory.CompanionTheory.BmuAdapt
