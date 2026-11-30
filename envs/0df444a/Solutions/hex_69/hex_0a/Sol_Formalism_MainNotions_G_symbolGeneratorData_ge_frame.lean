-- Prove2me | solution 1 for Formalism.MainNotions.G.symbolGeneratorData.ge_frame
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T12:45:20.218686+00:00
-- url     : https://prove2.me/submissions/d382af85-da10-4805-af6b-6a4538e36512

import Definitions.hex_65.hex_3b.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_GeneratorImageIsSymbol
import Definitions.hex_27.hex_41.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_GeOldest

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.symbolGeneratorData
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning Formalism.MainNotions.G.WittFrameLocaliserOrders
variable {n' r : ℕ} [NeZero n'] (F : Frames n' r)
namespace Formalism.MainNotions.G.symbolGeneratorData
theorem _root_.solution (L₁ N₁ : ℕ) (hV : F.Valid L₁ N₁) (j t : ℤ) (ht : posOf n' t ∈ F.TT) (h0 : F.fr j 0 ≤ t) :
    ∀ i, i < r → t ≤ F.fr j i → ∃ i' ≤ i, t = F.fr j i' := by
  intro i
  induction i with
  | zero => intro _ h; exact ⟨0, le_rfl, by omega⟩
  | succ i ih =>
    intro hi h
    by_cases h1 : t ≤ F.fr j i
    · obtain ⟨i', a, b⟩ := ih (by omega) h1
      exact ⟨i', by omega, b⟩
    · by_cases h2 : t = F.fr j (i + 1)
      · exact ⟨i + 1, le_rfl, h2⟩
      · exact absurd ht (hV.2.2.2.2.2.1 j i t hi (by omega) (by omega))
end Formalism.MainNotions.G.symbolGeneratorData
