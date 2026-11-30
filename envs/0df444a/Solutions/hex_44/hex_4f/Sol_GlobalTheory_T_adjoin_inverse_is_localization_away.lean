-- Prove2me | solution 1 for GlobalTheory.T.adjoin_inverse_is_localization_away
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T12:14:53.512654+00:00
-- url     : https://prove2.me/submissions/eda1e664-016f-4267-b5ab-146be3d1999d

import Mathlib
import Definitions.hex_00.hex_c7.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AdjoinInverseIsLocalizationAway
import Mathlib
import Definitions.hex_70.hex_06.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AdjoinInverseIsLocalizationAwayStatement
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_CompanionTheory_Ggeo_adjoin_inv_isLocalization_away


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (Ω : Type) [Field Ω] [CharZero Ω] (A S' : Subalgebra ℚ Ω) (G : Set Ω), A = Algebra.adjoin ℚ G →
    ∀ (g : A), g ≠ 0 → S' = Algebra.adjoin ℚ (insert (g : Ω)⁻¹ G) → ∀ (hle : A ≤ S'),
    @IsLocalization.Away A _ g S' _ (Subalgebra.inclusion hle).toRingHom.toAlgebra := by
  first | exact @GlobalTheory.CompanionTheory.Ggeo.adjoin_inv_isLocalization_away | exact GlobalTheory.CompanionTheory.Ggeo.adjoin_inv_isLocalization_away | (intros; apply GlobalTheory.CompanionTheory.Ggeo.adjoin_inv_isLocalization_away <;> assumption)
end _root_.GlobalTheory.T
