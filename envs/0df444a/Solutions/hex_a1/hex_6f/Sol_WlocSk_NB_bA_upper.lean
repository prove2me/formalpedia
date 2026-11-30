-- Prove2me | solution 1 for WlocSk.NB.bA_upper
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T16:23:52.237137+00:00
-- url     : https://prove2.me/submissions/6b81cffe-b504-4345-b5cb-e3e09357a02e

import Definitions.hex_30.hex_7e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_ColOfLeftInv
import Definitions.hex_f3.hex_98.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_DDMulApply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.QuantumDeterminants
noncomputable section
open WlocSk WlocSk.NB
variable {k r : ℕ}
namespace WlocSk.NB
theorem _root_.solution {g : Mx k r} (h : ColB g) : (bA g).IsUpperTriangular := by
  intro a b hab
  show g _ _ = 0
  rw [h.aa a b (le_of_lt hab), if_neg (ne_of_gt (show b < a from hab))]
end WlocSk.NB
