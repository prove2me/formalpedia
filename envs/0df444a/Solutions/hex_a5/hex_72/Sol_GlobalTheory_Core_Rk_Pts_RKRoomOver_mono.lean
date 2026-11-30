-- Prove2me | solution 1 for GlobalTheory.Core.Rk.Pts.RKRoomOver.mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T05:08:59.697061+00:00
-- url     : https://prove2.me/submissions/232bc594-c3fb-44b3-b081-c6df70a4d843

import Mathlib
import Definitions.hex_57.hex_d5.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_FiniteDimensionalMram
import Definitions.hex_4c.hex_56.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_RealisedChainTorusEq
import Theorems.hex_6f.hex_ef.Thm_GlobalTheory_Core_Rk_Pts_SomeAt_mono
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_9e.hex_a1.Thm_GlobalTheory_Core_Rk_PhiInt_mono


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.Rk
open Formalism.BasicNotions
open GlobalTheory.Core.Rk.Pts
variable (F : Pts)
variable {F}
namespace GlobalTheory.Core.Rk.Pts
namespace RKRoomOver
theorem _root_.solution {ε : ℝ} {Tr Tr' : ℝ → D7 → Prop} (h : F.RKRoomOver Tr ε) (hT : ∀ x D, Tr x D → Tr' x D) :
    F.RKRoomOver Tr' ε := by
  obtain ⟨CR, CT, h⟩ := h
  exact ⟨CR, CT, h.mono 0 fun x _ _ _ ⟨D', u', h1, h2⟩ => ⟨D', u', hT x D' h1, h2⟩⟩
end RKRoomOver
end GlobalTheory.Core.Rk.Pts
