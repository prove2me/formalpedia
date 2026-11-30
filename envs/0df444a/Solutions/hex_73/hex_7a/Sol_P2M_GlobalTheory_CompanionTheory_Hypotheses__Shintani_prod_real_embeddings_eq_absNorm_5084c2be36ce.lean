-- Prove2me | solution 1 for P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_prod_real_embeddings_eq_absNorm_5084c2be36ce
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T08:48:13.175804+00:00
-- url     : https://prove2.me/submissions/a1daf1b5-a553-43d1-a3ae-d3225cff2afc

import Mathlib
import Definitions.hex_62.hex_93.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelKlingenDeligneRibet_b182086b22504cac
import Definitions.hex_9c.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AbelContinuation
import Definitions.hex_23.hex_01.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_PartialZetaTwistedEntireDifference
import Theorems.hex_ec.hex_8b.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_prod_real_embeddings_eq_norm_5b4efdb9b76d
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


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
open NumberField Formalism.MainNotions.ShortIntervalPrimes GlobalTheory.RayZeta GlobalTheory.CompanionTheory.Hypotheses₂.Shintani
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.Shintani
variable {F : Type} [Field F] [NumberField F]
namespace GlobalTheory.CompanionTheory.Hypotheses₂.Shintani
theorem _root_.solution [IsTotallyReal F] [Fintype (F →+* ℝ)] (x : 𝓞 F) (hx : TotPos F (x : F)) :
    ∏ σ : F →+* ℝ, σ (x : F) = ((Ideal.absNorm (Ideal.span {x}) : ℕ) : ℝ) := by
  have hpos : 0 ≤ ∏ σ : F →+* ℝ, σ (x : F) := Finset.prod_nonneg fun σ _ => (hx σ).le
  have h := prod_real_embeddings_eq_norm (x : F)
  rw [← Algebra.coe_norm_int] at h
  rw [Ideal.absNorm_span_singleton]
  rw [h] at hpos ⊢
  push_cast at hpos ⊢
  rw [Nat.cast_natAbs, Int.cast_abs, abs_of_nonneg hpos]
end GlobalTheory.CompanionTheory.Hypotheses₂.Shintani
