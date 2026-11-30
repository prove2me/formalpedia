-- Prove2me | solution 1 for P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_classSummable_9a7878238456
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T11:01:39.925389+00:00
-- url     : https://prove2.me/submissions/ebabc7c2-7edc-42f2-9009-4a4f289351d7

import Mathlib
import Definitions.hex_62.hex_93.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelKlingenDeligneRibet_b182086b22504cac
import Definitions.hex_9c.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AbelContinuation
import Definitions.hex_b7.hex_d8.Def_ReciprocityTheory_Chebotarev_EulerSum
import Definitions.hex_02.hex_05.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_PartialZetaRayClassSummable
import Theorems.hex_c5.hex_c1.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_norm_natCast_cpow_neg_800a41d4591a
import Theorems.hex_de.hex_b9.Thm_GlobalTheory_RayZeta_IsRayL_congr
import Theorems.hex_6c.hex_76.Thm_ReciprocityTheory_Cheb_summable_absNorm_rpow_ideal


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open NumberField Formalism.MainNotions.ShortIntervalPrimes GlobalTheory.RayZeta
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.Shintani
namespace GlobalTheory.CompanionTheory.Hypotheses₂.Shintani
theorem _root_.solution : ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (𝔣 𝔞 𝔟 : Ideal (𝓞 F)) (J : Type) [Fintype J]
    (r : J → ℕ) (y : J → 𝓞 F) (v : ∀ j, Fin (r j) → 𝓞 F), ClassParam 𝔣 𝔞 𝔟 r y v → ∀ s : ℂ, 1 < s.re →
      Summable (fun I : {I : Ideal (𝓞 F) // CoprimeTo F 𝔣 I ∧ RayRel F 𝔣 I 𝔞} => ((Ideal.absNorm I.1 : ℕ) : ℂ) ^ (-s)) := by
  intro F _ _ _ 𝔣 𝔞 𝔟 J _ r y v _ s hs
  have h := (ReciprocityTheory.Cheb.summable_absNorm_rpow_ideal F hs).subtype
    {I : Ideal (𝓞 F) | CoprimeTo F 𝔣 I ∧ RayRel F 𝔣 I 𝔞}
  refine Summable.of_norm (h.congr fun I => ?_)
  exact (norm_natCast_cpow_neg _ hs).symm
end GlobalTheory.CompanionTheory.Hypotheses₂.Shintani
