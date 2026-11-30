-- Prove2me | solution 1 for Formalism.MainNotions.G.symbolGeneratorData.dv_frame_letter
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T20:52:04.35703+00:00
-- url     : https://prove2.me/submissions/4a0abb29-c41e-450b-8913-06ab73690927

import Definitions.hex_65.hex_3b.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_GeneratorImageIsSymbol
import Definitions.hex_16.hex_db.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_DvDegOtherMono
import Theorems.hex_0d.hex_2f.Thm_Formalism_MainNotions_G_symbolGeneratorData_dv_mem_letters
import Theorems.hex_8a.hex_4a.Thm_Formalism_MainNotions_G_symbolGeneratorData_dv_frame_lt
import Theorems.hex_21.hex_5b.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_frame_entry_le_last
import Theorems.hex_b2.hex_0a.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_frame_row_monotone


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
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning Formalism.MainNotions.G.WittFrameLocaliserOrders
variable {n' r : ℕ} [NeZero n'] (F : Frames n' r)
variable {F} {L₁ N₁ : ℕ}
namespace Formalism.MainNotions.G.symbolGeneratorData
theorem _root_.solution (hV : F.Valid L₁ N₁) (hr : 1 ≤ r) (j : ℤ) (l : ℕ) (hl : l < r) :
    F.fr (j - 1) l ∈ F.letters j := by
  rw [dv_mem_letters]
  have h1 := frame_row_monotone F L₁ N₁ hV (j - 1) l hl
  have h2 := frame_entry_le_last F L₁ N₁ hV (j - 1) l hl
  have h3 := dv_frame_lt hV j
  have h4 := frame_row_monotone F L₁ N₁ hV j (r - 1) (by omega)
  exact ⟨⟨h1, by omega⟩, (hV.2.2.2.2.1 (j - 1) l hl).1⟩
end Formalism.MainNotions.G.symbolGeneratorData
