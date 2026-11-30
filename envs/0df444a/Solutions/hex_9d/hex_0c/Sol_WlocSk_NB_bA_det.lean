-- Prove2me | solution 1 for WlocSk.NB.bA_det
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T15:25:15.901513+00:00
-- url     : https://prove2.me/submissions/f608349f-45e9-4342-b294-12c8607f0889

import Definitions.hex_30.hex_7e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_ColOfLeftInv
import Definitions.hex_f3.hex_98.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_DDMulApply
import Theorems.hex_a1.hex_6f.Thm_WlocSk_NB_bA_upper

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
theorem _root_.solution {g : Mx k r} (h : ColB g) : (bA g).det = 1 := by
  rw [det_of_isUpperTriangular (bA_upper h)]
  refine Finset.prod_eq_one fun a _ => ?_
  show g _ _ = 1
  rw [h.aa a a le_rfl, if_pos rfl]
end WlocSk.NB
