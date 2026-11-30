-- Prove2me | solution 1 for P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_coneBox_finite_02acb766882d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T08:32:28.469729+00:00
-- url     : https://prove2.me/submissions/72b0759b-9455-482e-8e27-c6262659bb5e

import Mathlib
import Definitions.hex_62.hex_93.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelKlingenDeligneRibet_b182086b22504cac
import Definitions.hex_9c.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AbelContinuation
import Definitions.hex_3a.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_RayClassConeParametrization

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField Formalism.MainNotions.ShortIntervalPrimes GlobalTheory.RayZeta
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.Shintani
variable {F : Type} [Field F] [NumberField F]
namespace GlobalTheory.CompanionTheory.Hypotheses₂.Shintani
theorem _root_.solution (𝔣 𝔟 : Ideal (𝓞 F)) {r : ℕ} (w : Fin r → 𝓞 F) : (coneBox 𝔣 𝔟 w).Finite := by
  have hB := Embeddings.finite_of_norm_le F ℂ (∑ φ : F →+* ℂ, ∑ i, ‖φ (w i : F)‖)
  refine Set.Finite.of_finite_image (f := fun y : 𝓞 F => (y : F)) (hB.subset ?_) RingOfIntegers.coe_injective.injOn
  rintro _ ⟨y, ⟨-, t, ht, e⟩, rfl⟩
  refine ⟨y.isIntegral_coe, fun φ => ?_⟩
  have h1 : ‖φ (y : F)‖ ≤ ∑ i, ‖φ (w i : F)‖ := by
    rw [e, map_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [map_mul, map_ratCast, norm_mul, Complex.norm_ratCast]
    have : |((t i : ℚ) : ℝ)| ≤ 1 := by
      rw [abs_of_pos (by exact_mod_cast (ht i).1)]
      exact_mod_cast (ht i).2
    exact mul_le_of_le_one_left (norm_nonneg _) this
  exact h1.trans (Finset.single_le_sum (f := fun φ : F →+* ℂ => ∑ i, ‖φ (w i : F)‖)
    (fun φ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ φ))
end GlobalTheory.CompanionTheory.Hypotheses₂.Shintani
