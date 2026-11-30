-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.dist_strictMono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T08:27:41.40053+00:00
-- url     : https://prove2.me/submissions/c2e4495f-c410-4615-9f1e-5b49b40fcebe

import Definitions.hex_d3.hex_9f.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_Transported
import Definitions.hex_4b.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_SegmentStatementHolds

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
theorem _root_.solution (TT : Finset (Fin n')) (j : Fin (numSeg TT)) : StrictMono (segDists TT j).get := (Finset.sortedLT_sort _).strictMono_get
end Formalism.MainNotions.ColumnSystems.Pf
