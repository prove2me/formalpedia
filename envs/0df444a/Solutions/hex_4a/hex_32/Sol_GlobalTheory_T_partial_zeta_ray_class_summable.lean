-- Prove2me | solution 1 for GlobalTheory.T.partial_zeta_ray_class_summable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T11:09:20.388444+00:00
-- url     : https://prove2.me/submissions/9c49d8ca-12c1-44d5-8cf1-e3f2b426a38c

import Mathlib
import Definitions.hex_02.hex_05.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_PartialZetaRayClassSummable
import Mathlib
import Definitions.hex_62.hex_93.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelKlingenDeligneRibet_b182086b22504cac
import Definitions.hex_9c.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AbelContinuation
import Definitions.hex_2c.hex_19.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_PartialZetaRayClassSummableStatement
import Theorems.hex_8d.hex_1d.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_classSummable_9a7878238456


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.MainNotions.ShortIntervalPrimes GlobalTheory.RayZeta GlobalTheory.CompanionTheory.Hypotheses₂.Shintani
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (𝔣 𝔞 𝔟 : Ideal (𝓞 F)) (J : Type) [Fintype J]
  (r : J → ℕ) (y : J → 𝓞 F) (v : ∀ j, Fin (r j) → 𝓞 F), ClassParam 𝔣 𝔞 𝔟 r y v → ∀ s : ℂ, 1 < s.re →
    Summable (fun I : {I : Ideal (𝓞 F) // CoprimeTo F 𝔣 I ∧ RayRel F 𝔣 I 𝔞} => ((Ideal.absNorm I.1 : ℕ) : ℂ) ^ (-s)) := by
  first | exact @GlobalTheory.CompanionTheory.Hypotheses₂.Shintani.classSummable | exact GlobalTheory.CompanionTheory.Hypotheses₂.Shintani.classSummable | (intros; apply GlobalTheory.CompanionTheory.Hypotheses₂.Shintani.classSummable <;> assumption)
end _root_.GlobalTheory.T
