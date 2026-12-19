-- Prove2me | solution 2 for Formalism.CohomologicalDescent.Down.hD
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-19T07:08:30.439949+00:00
-- url     : https://prove2.me/submissions/77df11b9-41d2-4831-ae37-2b739f65d7cf

import Definitions.hex_82.hex_78.Def_Formalism_PieriBlockIdeals_StatementDown
import Definitions.hex_42.hex_86.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_WeightBounds
import Definitions.hex_32.hex_9e.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_ColumnsPieriSkeleton
import Definitions.hex_ea.hex_40.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_RealOfSkeleton
import Definitions.hex_1b.hex_ef.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_IrreducibleGeneration
import Definitions.hex_0a.hex_77.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_CorollaryOfParamsLinkage
import Theorems.hex_40.hex_d0.Thm_Formalism_CohomologicalDescent_Down_hG

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.Down
namespace Formalism.CohomologicalDescent.Down
theorem _root_.solution : LD.LemmaD := by
  unfold LD.LemmaD LD.LemmaDAt
  intro l p q w lam2 hl ha hb eL hE i μ hμ
  exact hG l p q w lam2 (fun _ => 0) hl ha hb antitone_const _ eL (fun μ2 _ => hE μ2) i μ hμ le_rfl
end Formalism.CohomologicalDescent.Down
