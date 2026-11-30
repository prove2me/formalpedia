-- Prove2me | solution 1 for Formalism.MainNotions.G.ExtremalProjector.cn_NO_rev
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T20:33:45.957068+00:00
-- url     : https://prove2.me/submissions/24840635-065f-40cd-a4eb-e35ebaeaee46

import Definitions.hex_06.hex_82.Def_Formalism_SharpRestriction_GrowthBounds_TruncatedChains_CnStepsTail
import Definitions.hex_61.hex_a1.Def_Formalism_SharpRestriction_GrowthBounds_TruncatedChains_CnNOOfNormal
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_a3.hex_c2.Thm_Formalism_MainNotions_G_ExtremalProjector_cn_idx_rev
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.ExtremalProjector
open Formalism.MainNotions.G
variable {n : ℕ}
namespace Formalism.MainNotions.G.ExtremalProjector
theorem _root_.solution {j : ℕ} {l : List (Fin n × Fin n)} (h : NO n j l) : NO n j l.reverse := by
  unfold NO at h ⊢
  obtain ⟨hnd, hb, hc, ht⟩ := h
  refine ⟨List.nodup_reverse.2 hnd, fun ab hab => hb ab (List.mem_reverse.1 hab),
    fun x y hj hxy => List.mem_reverse.2 (hc x y hj hxy), ?_⟩
  intro x y z hj hxy hyz
  have e1 := cn_idx_rev hnd (hc x y hj hxy)
  have e2 := cn_idx_rev hnd (hc x z hj (hxy.trans hyz))
  have e3 := cn_idx_rev hnd (hc y z (hj.trans hxy.le) hyz)
  have o := ht x y z hj hxy hyz
  omega
end Formalism.MainNotions.G.ExtremalProjector
