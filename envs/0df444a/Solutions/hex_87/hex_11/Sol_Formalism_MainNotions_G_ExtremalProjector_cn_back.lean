-- Prove2me | solution 1 for Formalism.MainNotions.G.ExtremalProjector.cn_back
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T09:00:12.082195+00:00
-- url     : https://prove2.me/submissions/dd30aa28-f9fb-4ae9-97cd-7f1bb90807f4

import Definitions.hex_01.hex_4d.Def_Formalism_SharpRestriction_GrowthBounds_TruncatedChains_IdxOfAppendSecond
import Definitions.hex_92.hex_38.Def_Formalism_SharpRestriction_GrowthBounds_TruncatedChains_CnNODrop
import Theorems.hex_39.hex_18.Thm_Formalism_MainNotions_G_ExtremalProjector_cn_NO_drop
import Theorems.hex_a8.hex_2c.Thm_Formalism_MainNotions_G_ExtremalProjector_cn_NO_rev
import Theorems.hex_cb.hex_c2.Thm_Formalism_MainNotions_G_ExtremalProjector_cn_sort
import Theorems.hex_77.hex_df.Thm_Formalism_MainNotions_G_ExtremalProjector_cn_steps_rev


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
theorem _root_.solution {j : ℕ} {l : List (Fin n × Fin n)} (h : NO n j l) :
    ∃ l' R, Steps n l (l' ++ R) ∧ NO n (j + 1) l' := by
  obtain ⟨lF, lG, hs, hno, hF, hG⟩ :=
    cn_sort (meas j l.reverse + 1) l.reverse (cn_NO_rev h) (Nat.lt_succ_self _)
  refine ⟨lG.reverse, lF.reverse, ?_, cn_NO_rev (cn_NO_drop hno hF hG)⟩
  have h2 := cn_steps_rev hs
  rwa [List.reverse_reverse, List.reverse_append] at h2
end Formalism.MainNotions.G.ExtremalProjector
