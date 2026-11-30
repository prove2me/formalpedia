-- Prove2me | solution 1 for LateralTheory.KummerTheory.SHInsep_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T19:22:37.273253+00:00
-- url     : https://prove2.me/submissions/5f7aee98-12f8-4c8f-969f-7a0f5d81db34

import Definitions.hex_ef.hex_35.Def_Development_EtaleCohomology_KummerTheory_InjSlice
import Definitions.hex_3c.hex_88.Def_Development_EtaleCohomology_KummerTheory_SHInsepPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct
open GlobalTheory.EtC
open LateralTheory LateralTheory.KummerTheory
namespace LateralTheory.KummerTheory
theorem _root_.solution (hL : SHInsepLoc) (hH : SHInsepHens) (hR : SHInsepRes) : SHInsep := by
  intro κ K A _ _ _ _ _ _ hA
  have := hL κ K A hA
  exact ⟨hH κ K A hA, hR κ K A hA⟩
end LateralTheory.KummerTheory
