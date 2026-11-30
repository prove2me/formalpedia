-- Prove2me | solution 1 for GlobalTheory.SignedHC.IsRegular.card_lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:27:42.99686+00:00
-- url     : https://prove2.me/submissions/6a3852d2-8b1f-44e3-a579-b55a8bc22a7d

import Mathlib
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_66.hex_fe.Def_Development_AbelianVarietyTheory_Definitions_Foundations_StrictInterlaceIffDescEnum
import Theorems.hex_72.hex_ab.Thm_GlobalTheory_SignedHC_entries_lift

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Finset
open GlobalTheory GlobalTheory.SignedHC
namespace GlobalTheory.SignedHC
namespace IsRegular
theorem _root_.solution {S : SPar} (hS : IsRegular S) (o : Orientation) {c : ℚ} {t : ℕ}
    (h : Disjoint (entries S) (TPar.block c t)) : (SignedHC.lift o c t S).card = S.card + t := by
  rw [← (hS.lift o h).card_entries, entries_lift, card_union_of_disjoint h, card_block, hS.card_entries]
end IsRegular
end GlobalTheory.SignedHC
