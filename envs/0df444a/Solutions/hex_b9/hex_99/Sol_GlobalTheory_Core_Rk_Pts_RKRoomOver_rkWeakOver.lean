-- Prove2me | solution 1 for GlobalTheory.Core.Rk.Pts.RKRoomOver.rkWeakOver
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T12:21:41.282185+00:00
-- url     : https://prove2.me/submissions/d2b68577-743c-4ead-9d45-a4ea2d2072c5

import Mathlib
import Definitions.hex_57.hex_d5.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_FiniteDimensionalMram
import Definitions.hex_4c.hex_56.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_RealisedChainTorusEq
import Theorems.hex_6f.hex_ef.Thm_GlobalTheory_Core_Rk_Pts_SomeAt_mono
import Theorems.hex_a5.hex_72.Thm_GlobalTheory_Core_Rk_Pts_RKRoomOver_mono
import Theorems.hex_1f.hex_a2.Thm_GlobalTheory_Core_Rk_Pts_RKWeakOver_mono
import Theorems.hex_83.hex_17.Thm_GlobalTheory_Core_Rk_RK_share
import Theorems.hex_85.hex_ee.Thm_GlobalTheory_Core_Rk_room_le_and_share_le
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
variable {F : Pts}
namespace GlobalTheory.Core.Rk.Pts
namespace RKRoomOver
theorem _root_.solution {ε : ℝ} {Tr : ℝ → D7 → Prop} (h : F.RKRoomOver Tr ε) (hε : 0 < ε) : F.RKWeakOver Tr ε := by
  obtain ⟨CR, CT, h⟩ := h
  obtain ⟨x₁, hx₁⟩ := room_le_and_share_le hε CR
  exact ⟨CT, h.mono x₁ fun x hx i u ⟨D', u', h1, h2, h3, h4⟩ =>
    ⟨D', u', h1, h2, ⟨le_trans (sub_le_sub_left (hx₁ x hx).1 _) h3.1, h3.2⟩, h4.share (hx₁ x hx).2⟩⟩
end RKRoomOver
end GlobalTheory.Core.Rk.Pts
