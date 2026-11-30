-- Prove2me | solution 1 for GlobalTheory.T.exists_mixed_difference_expansion
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T10:15:07.714324+00:00
-- url     : https://prove2.me/submissions/31331d29-a174-4cb3-899a-8d39534579cb

import Mathlib
import Definitions.hex_f3.hex_62.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_ExistsMixedDifferenceExpansion
import Definitions.hex_53.hex_d7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_BundleChernComparison
import Definitions.hex_1c.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsFlagIndependence
import Definitions.hex_73.hex_00.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_ExistsMixedDifferenceExpansionStatement
import Theorems.hex_ba.hex_d5.Thm_GlobalTheory_CompanionTheory_Ar_Num_exists_mixExpansion_mixDiff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GroundTheory.Heights₂.Heights.NumbersDVR GlobalTheory.CompanionTheory.Ar.Num
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (σ : Type) [Fintype σ] (n : ℕ) (F : MvPolynomial σ ℝ), F.IsHomogeneous n → ∃ Gs, IsMixExpansion (n - 1) (mixDiff F) Gs := by
  first | exact @GlobalTheory.CompanionTheory.Ar.Num.exists_mixExpansion_mixDiff | exact GlobalTheory.CompanionTheory.Ar.Num.exists_mixExpansion_mixDiff | (intros; apply GlobalTheory.CompanionTheory.Ar.Num.exists_mixExpansion_mixDiff <;> assumption)
end _root_.GlobalTheory.T
