-- Prove2me | solution 1 for Formalism.MainNotions.G.ExtremalProjector.cn_meas_lt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T20:13:11.450062+00:00
-- url     : https://prove2.me/submissions/fd691ea5-da29-4f61-b36c-db70ef4bd591

import Definitions.hex_61.hex_a1.Def_Formalism_SharpRestriction_GrowthBounds_TruncatedChains_CnNOOfNormal
import Definitions.hex_01.hex_4d.Def_Formalism_SharpRestriction_GrowthBounds_TruncatedChains_IdxOfAppendSecond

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
theorem _root_.solution {j : ℕ} {l l' : List (Fin n × Fin n)}
    (h1 : ∀ r : Fin n × Fin n, r.1.val = j → l'.idxOf r ≤ l.idxOf r) (r0 : Fin n × Fin n) (h0 : r0.1.val = j)
    (h2 : l'.idxOf r0 < l.idxOf r0) : meas j l' < meas j l := by
  unfold meas
  apply Finset.sum_lt_sum
  · intro r _
    split_ifs with hr
    · exact h1 r hr
    · exact le_rfl
  · refine ⟨r0, Finset.mem_univ _, ?_⟩
    rw [if_pos h0, if_pos h0]
    exact h2
end Formalism.MainNotions.G.ExtremalProjector
