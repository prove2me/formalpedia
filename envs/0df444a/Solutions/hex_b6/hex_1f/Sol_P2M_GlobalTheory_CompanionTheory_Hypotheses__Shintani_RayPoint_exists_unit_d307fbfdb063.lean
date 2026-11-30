-- Prove2me | solution 1 for P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_RayPoint_exists_unit_d307fbfdb063
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T08:43:09.62438+00:00
-- url     : https://prove2.me/submissions/9c6a7f6c-83f2-4fe6-9fb8-6818c03b3756

import Mathlib
import Definitions.hex_62.hex_93.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelKlingenDeligneRibet_b182086b22504cac
import Definitions.hex_9c.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AbelContinuation
import Definitions.hex_3a.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_RayClassConeParametrization
import Theorems.hex_de.hex_b9.Thm_GlobalTheory_RayZeta_IsRayL_congr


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
namespace RayPoint
theorem _root_.solution [IsTotallyReal F] {𝔣 𝔟 : Ideal (𝓞 F)} {ξ ξ' : 𝓞 F} (h : RayPoint 𝔣 𝔟 ξ) (h' : RayPoint 𝔣 𝔟 ξ')
    (e : Ideal.span {ξ} = Ideal.span {ξ'}) : ∃ u ∈ congUnits 𝔣, ξ' = (u : 𝓞 F) * ξ := by
  obtain ⟨u, hu⟩ := Ideal.span_singleton_eq_span_singleton.1 e
  refine ⟨u, ⟨?_, fun σ => ?_⟩, by rw [← hu, mul_comm]⟩
  · have : (u : 𝓞 F) - 1 = ((ξ' - 1) - (ξ - 1)) - (ξ - 1) * ((u : 𝓞 F) - 1) := by linear_combination hu
    rw [this]
    exact 𝔣.sub_mem (𝔣.sub_mem h'.2.1 h.2.1) (𝔣.mul_mem_right _ h.2.1)
  · have e3 : σ (ξ : F) * σ (((u : 𝓞 F)) : F) = σ (ξ' : F) := by
      rw [← map_mul]
      congr 1
      exact congrArg (fun z : 𝓞 F => (z : F)) hu
    exact (mul_pos_iff_of_pos_left (h.2.2 σ)).1 (e3 ▸ h'.2.2 σ)
end RayPoint
end GlobalTheory.CompanionTheory.Hypotheses₂.Shintani
