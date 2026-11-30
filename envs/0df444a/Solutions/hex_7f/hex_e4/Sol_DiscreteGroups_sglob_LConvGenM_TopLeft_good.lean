-- Prove2me | solution 1 for DiscreteGroups.sglob.LConvGenM.TopLeft.good
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T07:57:13.340135+00:00
-- url     : https://prove2.me/submissions/e29dacb4-0c7c-4ba5-8bc6-ae44e8c3febf

import Definitions.hex_48.hex_47.Def_Development_DiscreteGroups_GlobalIrreducibility_GoodColUInv
import Definitions.hex_de.hex_32.Def_Development_DiscreteGroups_GlobalIrreducibility_EntriesOfMemUnipRad

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.style.haveILetI false
set_option linter.unusedVariables false
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel GlobalTheory.Whittaker Matrix
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.LConvGenM
variable {k : Type} [Field k] {n : ℕ}
namespace DiscreteGroups.sglob.LConvGenM
namespace TopLeft
theorem _root_.solution {j : ℕ} {x : Matrix (Fin n) (Fin n) k} (hx : TopLeft j x) : Good j x :=
  fun i l h => hx i l (by omega)
end TopLeft
end DiscreteGroups.sglob.LConvGenM
