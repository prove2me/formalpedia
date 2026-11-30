-- Prove2me | solution 1 for Formalism.MainNotions.G.symbolGeneratorData.dv_Arow_inj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T20:51:52.05248+00:00
-- url     : https://prove2.me/submissions/09bfc5ba-92bc-4ad7-af52-e769ed871085

import Definitions.hex_65.hex_3b.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_GeneratorImageIsSymbol
import Definitions.hex_16.hex_db.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_DvDegOtherMono
import Theorems.hex_b1.hex_9f.Thm_Formalism_MainNotions_G_symbolGeneratorData_dv_Arow_anti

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
theorem _root_.solution (hV : F.Valid L₁ N₁) (hn : Even n') (hr : 1 ≤ r) (x : ℤ) (l l' : ℕ) (hl : l < r) (hl' : l' < r)
    (h : Arow F x l = Arow F x l') : l = l' := by
  rcases lt_trichotomy l l' with g | g | g
  · have := dv_Arow_anti hV hn hr x l l' g hl'; omega
  · exact g
  · have := dv_Arow_anti hV hn hr x l' l g hl; omega
end Formalism.MainNotions.G.symbolGeneratorData
