-- Prove2me | solution 1 for Formalism.MainNotions.G.symbolGeneratorData.dv_Arow_anti
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T12:59:25.093679+00:00
-- url     : https://prove2.me/submissions/ceef819d-a8b5-4407-9d31-66aa8d5e7278

import Definitions.hex_65.hex_3b.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_GeneratorImageIsSymbol
import Definitions.hex_16.hex_db.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_DvDegOtherMono
import Theorems.hex_73.hex_aa.Thm_Formalism_MainNotions_G_symbolGeneratorData_dv_ev_dec
import Theorems.hex_85.hex_da.Thm_Formalism_MainNotions_G_symbolGeneratorData_dv_Arow_get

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
theorem _root_.solution (hV : F.Valid L₁ N₁) (hn : Even n') (hr : 1 ≤ r) (x : ℤ) (l l' : ℕ) (h : l < l') (hl : l' < r) :
    Arow F x l' < Arow F x l := by
  rw [dv_Arow_get hV hn hr x l (by omega), dv_Arow_get hV hn hr x l' hl]
  exact (List.pairwise_iff_getElem.1 (dv_ev_dec F x)) l l' _ _ h
end Formalism.MainNotions.G.symbolGeneratorData
