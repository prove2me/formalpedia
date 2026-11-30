-- Prove2me | solution 1 for Formalism.MainNotions.G.symbolGeneratorData.ph_Arow_shift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T20:55:08.452561+00:00
-- url     : https://prove2.me/submissions/01f512e5-13fc-461a-a10a-0f1866005f20

import Definitions.hex_27.hex_41.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_GeOldest
import Definitions.hex_1a.hex_db.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_LeadingDepthOneMemClosure
import Definitions.hex_41.hex_30.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_PhProdShift
import Theorems.hex_16.hex_75.Thm_Formalism_MainNotions_G_symbolGeneratorData_ph_geN_shift
import Theorems.hex_7b.hex_44.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_posOf_add_mul_alt
import Theorems.hex_a1.hex_c8.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_window_holds_even_tops
import Theorems.hex_41.hex_ca.Thm_Formalism_MainNotions_G_symbolGeneratorData_ge_Arow
import Theorems.hex_43.hex_e7.Thm_Formalism_MainNotions_G_symbolGeneratorData_ge_N_inj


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
variable {n' r : ℕ} [NeZero n'] (F : Frames n' r) {L₁ N₁ : ℕ}
namespace Formalism.MainNotions.G.symbolGeneratorData
theorem _root_.solution (hV : F.Valid L₁ N₁) (hn : Even n') (hr : 1 ≤ r) (x t : ℤ) (l : ℕ) (hl : l < r) :
    Arow F (x + n' * t) l = Arow F x l + n' * t := by
  have h1 := window_holds_even_tops n' r F L₁ N₁ hV hn hr (x + n' * t) l hl
  have h2 := window_holds_even_tops n' r F L₁ N₁ hV hn hr x l hl
  have g1 := ge_Arow F L₁ N₁ hV hn hr (x + n' * t) l hl
  have g2 := ge_Arow F L₁ N₁ hV hn hr x l hl
  have hev : Even ((n' : ℤ) * t) := by
    have : Even (n' : ℤ) := by exact_mod_cast hn
    exact this.mul_right t
  have e : Arow F (x + n' * t) l = (Arow F (x + n' * t) l - n' * t) + n' * t := by ring
  have g3 : geN F x (Arow F (x + n' * t) l - n' * t) = l := by
    rw [← ph_geN_shift F hn x _ t, ← e]; exact g1
  have hT : posOf n' (Arow F (x + n' * t) l - n' * t) ∈ F.TT := by
    rw [← posOf_add_mul_alt _ t, ← e]; exact h1.2.1
  have := ge_N_inj F (by linarith [h1.2.2]) h2.2.2 hT (h1.1.sub hev) h2.2.1 h2.1 (g3.trans g2.symm)
  linarith
end Formalism.MainNotions.G.symbolGeneratorData
