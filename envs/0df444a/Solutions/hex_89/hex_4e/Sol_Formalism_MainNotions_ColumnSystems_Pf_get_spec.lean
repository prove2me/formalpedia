-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.get_spec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T09:37:09.384049+00:00
-- url     : https://prove2.me/submissions/e2d6cba2-93b1-4b83-a2b6-93bab01742f6

import Definitions.hex_d3.hex_9f.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_Transported
import Definitions.hex_4b.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_SegmentStatementHolds
import Theorems.hex_0a.hex_94.Thm_Formalism_MainNotions_ColumnSystems_Pf_mem_dists

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G
variable {n' : ℕ}
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution (TT : Finset (Fin n')) (j : Fin (numSeg TT)) (i : Fin (segS TT j)) :
    ∃ s, (s ∈ TT ∧ ¬ Even s.val ∧ 0 < cdist (segStart TT j) s ∧
      cdist (segStart TT j) s < segG TT j) ∧ cdist (segStart TT j) s = (segDists TT j).get i := mem_dists.1 (List.get_mem _ _)
end Formalism.MainNotions.ColumnSystems.Pf
