-- Prove2me | solution 2 for GlobalTheory.T.local_content_zeta_series
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T12:24:08.772837+00:00
-- url     : https://prove2.me/submissions/043e1ac7-708a-48ef-bc34-e15600546a40

import Mathlib
import Definitions.hex_92.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalContentZetaSeries
import Definitions.hex_40.hex_cb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsContent
import Definitions.hex_3e.hex_d1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalContentZetaSeriesStatement
import Theorems.hex_67.hex_2c.Thm_GlobalTheory_CompanionTheory_WeilSiegel_HypMass_Content_content
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
open GlobalTheory.CompanionTheory.WeilSiegel.Frame GlobalTheory.CompanionTheory.WeilSiegel.Free GlobalTheory.CompanionTheory.WeilSiegel.HypStep GlobalTheory.CompanionTheory.WeilSiegel.HypMass
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ (d : ℕ) (b : Module.Basis (Fin d) F E), ∀ᶠ v : HeightOneSpectrum (𝓞 F) in Filter.cofinite, ∃ (ι : Type) (_ : Countable ι) (c : ι → Fv F v ⊗[F] E) (w : ι → ℕ), IsContent σ b v c w ∧ ∀ s : ℕ, 1 ≤ s → HasSum (fun i => (((qv v : ℝ) ^ w i)⁻¹) ^ s) (zetaV E v s) := by
  first | exact @GlobalTheory.CompanionTheory.WeilSiegel.HypMass.Content.content | exact GlobalTheory.CompanionTheory.WeilSiegel.HypMass.Content.content | (intros; apply GlobalTheory.CompanionTheory.WeilSiegel.HypMass.Content.content <;> assumption)
end _root_.GlobalTheory.T
