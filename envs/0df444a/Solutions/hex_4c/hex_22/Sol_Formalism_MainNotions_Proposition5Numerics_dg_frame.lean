-- Prove2me | solution 1 for Formalism.MainNotions.Proposition5Numerics.dg_frame
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-10T13:48:51.426408+00:00
-- url     : https://prove2.me/submissions/0bf83c2b-b529-40bf-a2a0-b0ddf9fcef78

import Definitions.hex_3f.hex_8c.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_LevImgCoeffBigM
import Definitions.hex_2b.hex_1f.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_ValuationOneEqZero
import Theorems.hex_99.hex_90.Thm_Formalism_MainNotions_G_Joints_HomD_zero
import Theorems.hex_12.hex_ef.Thm_Formalism_MainNotions_Proposition5Numerics_CoefGe_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.Proposition5Numerics
open Formalism.MainNotions.G Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideWords
variable {n' r : ℕ} [NeZero n'] (Fr : Frames n' r) {L₁ N₁ : ℕ}
variable {Fr}
variable {J : ℕ} [NeZero J] {nL : ZMod J → ℕ}
namespace Formalism.MainNotions.Proposition5Numerics
theorem _root_.solution (hV : Fr.Valid L₁ N₁) (j t : ℤ) (ht : posOf n' t ∈ Fr.TT) (h0 : Fr.fr j 0 ≤ t) :
    ∀ i, i < r → t ≤ Fr.fr j i → ∃ i' ≤ i, t = Fr.fr j i' := by
  intro i
  induction i with
  | zero =>
    intro _ ht0
    exact ⟨0, le_rfl, le_antisymm ht0 h0⟩
  | succ k ih =>
    intro hk htk
    by_cases hle : t ≤ Fr.fr j k
    · obtain ⟨i', hi', he⟩ := ih (by omega) hle
      exact ⟨i', by omega, he⟩
    · push_neg at hle
      rcases htk.lt_or_eq with hlt | heq
      · exact absurd ht (hV.2.2.2.2.2.1 j k t (by omega) hle hlt)
      · exact ⟨k + 1, le_rfl, heq⟩
end Formalism.MainNotions.Proposition5Numerics
