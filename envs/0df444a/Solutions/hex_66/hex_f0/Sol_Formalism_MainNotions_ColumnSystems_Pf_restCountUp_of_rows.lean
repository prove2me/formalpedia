-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.restCountUp_of_rows
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T21:45:20.557143+00:00
-- url     : https://prove2.me/submissions/3ba3b867-7905-4273-8caf-79e08c1941d8

import Definitions.hex_4f.hex_9c.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_KLettersDegEven
import Definitions.hex_83.hex_24.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_SegmentChainDegreeEven
import Theorems.hex_26.hex_0f.Thm_Formalism_MainNotions_ColumnSystems_Pf_restMatchUp_of
import Theorems.hex_49.hex_6b.Thm_Formalism_MainNotions_ColumnSystems_Pf_restCountUp_of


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
open Formalism.MainNotions.G Function
variable {s r : ℕ}
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution (hCD : ChainDimAt) (hNB : NumBranchAt) (hR : RestFirstRows) : RestCountUp := restCountUp_of hCD hNB (restMatchUp_of hR)
end Formalism.MainNotions.ColumnSystems.Pf
