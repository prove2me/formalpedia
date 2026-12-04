-- Prove2me | solution 2 for GlobalTheory.T.local_frame_idempotent_factor_cases
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T09:32:30.124513+00:00
-- url     : https://prove2.me/submissions/961fb31d-3a30-4ed7-9d75-0627a02342b1

import Mathlib
import Definitions.hex_ac.hex_37.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalFrameIdempotentFactorCases
import Definitions.hex_d5.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SelfDualAt
import Definitions.hex_b8.hex_3f.Def_Formalism_LocalToGlobal_HermitianForms_TiedStep
import Definitions.hex_34.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalFrameIdempotentFactorCasesStatement
import Theorems.hex_95.hex_06.Thm_GlobalTheory_St_G_local_idempotent_cases


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.UG Formalism.L2.Forms NumberField IsDedekindDomain Matrix GlobalTheory.St.G
open scoped TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (n : ℕ) (v : HeightOneSpectrum (𝓞 F)) (sp : E ⊗[F] v.adicCompletion F ≃+* v.adicCompletion F × v.adicCompletion F), (∀ x, sp (sigR σ (v.adicCompletion F) x) = swapR _ (sp x)) → (∀ a : v.adicCompletion F, sp ((1 : E) ⊗ₜ[F] a) = (a, a)) → ∀ (g : ℕ), (g : 𝓞 F) ∈ v.asIdeal → ∀ (L : Submodule (𝓞 E) (Fin n → E)), IsLat L → 0 < n → ∀ e : E ⊗[F] v.adicCompletion F, e * e = e → e * sigR σ (v.adicCompletion F) e = 0 → (∀ y ∈ loc v L, ∃ z ∈ loc v L, (1 - e - sigR σ (v.adicCompletion F) e) • y = (g : E ⊗[F] v.adicCompletion F) • z) → sp e = (1, 0) ∨ sp e = (0, 1) := by
  first | exact @GlobalTheory.St.G.local_idempotent_cases | exact GlobalTheory.St.G.local_idempotent_cases | (intros; apply GlobalTheory.St.G.local_idempotent_cases <;> assumption)
end _root_.GlobalTheory.T
