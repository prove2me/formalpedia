-- Prove2me | solution 1 for Formalism.MainNotions.G.symbolGeneratorData.dv_Arow_letter
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T20:55:04.067249+00:00
-- url     : https://prove2.me/submissions/cbdc4951-eb4d-4af1-80b9-7952628b55dd

import Definitions.hex_65.hex_3b.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_GeneratorImageIsSymbol
import Definitions.hex_16.hex_db.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_DvDegOtherMono
import Theorems.hex_91.hex_d2.Thm_Formalism_MainNotions_G_symbolGeneratorData_dv_Arow_ge
import Theorems.hex_0d.hex_2f.Thm_Formalism_MainNotions_G_symbolGeneratorData_dv_mem_letters
import Theorems.hex_ad.hex_10.Thm_Formalism_MainNotions_G_symbolGeneratorData_dv_mem_nonW
import Theorems.hex_a1.hex_c8.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_window_holds_even_tops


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
theorem _root_.solution (hV : F.Valid L₁ N₁) (hn : Even n') (hr : 1 ≤ r) (j x : ℤ) (hx : x ∈ nonW F j)
    (l : ℕ) (hl : l < r) : Arow F x l ∈ F.letters j := by
  rw [dv_mem_nonW, dv_mem_letters] at hx
  have h1 := window_holds_even_tops n' r F L₁ N₁ hV hn hr x l hl
  rw [dv_mem_letters]
  exact ⟨⟨dv_Arow_ge hV hn hr j x hx.2 l hl, by omega⟩, h1.2.1⟩
end Formalism.MainNotions.G.symbolGeneratorData
