-- Prove2me | solution 1 for Formalism.MainNotions.G.symbolGeneratorData.even_of_lower_letter
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T20:48:26.363506+00:00
-- url     : https://prove2.me/submissions/48e62660-66b1-46ac-b571-3bd29a7252c6

import Definitions.hex_65.hex_3b.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_GeneratorImageIsSymbol
import Definitions.hex_c0.hex_2b.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_CoeUntopDLeAlt
import Theorems.hex_c2.hex_cf.Thm_Formalism_MainNotions_G_KapIDef_mem_Icc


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
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.symbolGeneratorData
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning Formalism.MainNotions.G.WittFrameLocaliserOrders Formalism.MainNotions.CovariantDegrees
variable {n' r : ℕ} [NeZero n'] (F : Frames n' r) {L₁ N₁ : ℕ}
namespace Formalism.MainNotions.G.symbolGeneratorData
theorem _root_.solution (hV : F.Valid L₁ N₁) (hr : 1 ≤ r) (j x : ℤ) (hx : x ∈ F.letters j) (hW : F.IsW j x) : Even x := by
  obtain ⟨hx1, hx2⟩ := Finset.mem_filter.1 hx
  have hx3 := (Finset.mem_Icc.1 hx1).1
  have claim : ∀ i, i < r → x ≤ F.fr (j - 1) i → ∃ i', i' < r ∧ x = F.fr (j - 1) i' := by
    intro i
    induction i with
    | zero => intro h0 h; exact ⟨0, h0, le_antisymm h hx3⟩
    | succ i ih =>
      intro hi h
      by_cases h1 : x ≤ F.fr (j - 1) i
      · exact ih (by omega) h1
      · by_cases h2 : x = F.fr (j - 1) (i + 1)
        · exact ⟨i + 1, hi, h2⟩
        · exact absurd hx2 (hV.2.2.2.2.2.1 (j - 1) i x hi (by omega) (by omega))
  obtain ⟨i', hi', rfl⟩ := claim (r - 1) (by omega) hW
  exact (hV.2.2.2.2.1 (j - 1) i' hi').2
end Formalism.MainNotions.G.symbolGeneratorData
