-- Prove2me | solution 1 for DiscreteGroups.sglob.DzFe.hpGL_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T00:04:49.162476+00:00
-- url     : https://prove2.me/submissions/c9467ad8-d3e8-4708-abcc-b7cc9270ad00

import Mathlib
import Definitions.hex_08.hex_a7.Def_Development_DiscreteGroups_GlobalIrreducibility_DzFeMat
import Definitions.hex_d8.hex_e9.Def_Development_DiscreteGroups_GlobalIrreducibility_DzFeDec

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
set_option linter.unusedSimpArgs false
open GlobalTheory.GLq GlobalTheory.Whittaker GlobalTheory.SmGL Matrix
open scoped Classical
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzFe
variable {g : ℕ} [Fact g.Prime] {m : ℕ}
namespace DiscreteGroups.sglob.DzFe
theorem _root_.solution (r : Fin (m + 1) → ZMod g) (hr : r (Fin.last m) ≠ 0) :
    ((hpGL r hr : Gn g (m + 1)) : Mt g (m + 1)) = Hp r := rfl
end DiscreteGroups.sglob.DzFe
