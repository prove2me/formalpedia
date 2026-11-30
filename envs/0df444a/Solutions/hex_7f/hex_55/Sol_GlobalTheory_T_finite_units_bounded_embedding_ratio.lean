-- Prove2me | solution 1 for GlobalTheory.T.finite_units_bounded_embedding_ratio
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T11:21:48.406907+00:00
-- url     : https://prove2.me/submissions/e8b77dd5-88c9-4dee-b3d5-6f2d7fcba82b

import Mathlib
import Definitions.hex_29.hex_cd.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_FiniteUnitsBoundedEmbeddingRatio
import Definitions.hex_62.hex_93.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelKlingenDeligneRibet_b182086b22504cac
import Definitions.hex_9c.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AbelContinuation
import Definitions.hex_35.hex_78.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_CongSubgroup
import Definitions.hex_dc.hex_51.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_FiniteUnitsBoundedEmbeddingRatioStatement
import Theorems.hex_c6.hex_0a.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_finite_totPos_units_bounded_ratio_2d501bfae66c


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField NumberField.Units NumberField.Units.dirichletUnitTheorem GlobalTheory.CompanionTheory.Hypotheses₂.Shintani GlobalTheory.CompanionTheory.Hypotheses₂.Shintani.Cones
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (R : ℝ),
    {u : (𝓞 F)ˣ | TotPos F ((u : 𝓞 F) : F) ∧ ∀ σ τ : F →+* ℝ, σ ((u : 𝓞 F) : F) ≤ R * τ ((u : 𝓞 F) : F)}.Finite := by
  first | exact @GlobalTheory.CompanionTheory.Hypotheses₂.Shintani.finite_totPos_units_bounded_ratio | exact GlobalTheory.CompanionTheory.Hypotheses₂.Shintani.finite_totPos_units_bounded_ratio | (intros; apply GlobalTheory.CompanionTheory.Hypotheses₂.Shintani.finite_totPos_units_bounded_ratio <;> assumption)
end _root_.GlobalTheory.T
