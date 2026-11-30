-- Prove2me | solution 2 for WlocSk.NB.continuous_cE
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-30T14:22:07.155026+00:00
-- url     : https://prove2.me/submissions/715b79de-34ef-4221-9050-0bf001cce8b2

import Definitions.hex_f3.hex_98.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_DDMulApply
import Definitions.hex_3e.hex_b9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_NilpotentChartRightInverse
import Theorems.hex_89.hex_58.Thm_WlocSk_NB_continuous_cB
import Theorems.hex_be.hex_02.Thm_WlocSk_NB_continuous_cF
import Theorems.hex_d2.hex_d7.Thm_Formalism_MainNotions_BridgeCSB_Fil_neg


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
theorem _root_.solution : Continuous (cE (k := k) (r := r)) := by
  show Continuous fun x => -(dD k * ((cB x)ᴴ * cF x))
  exact (continuous_const.matrix_mul (continuous_cB.matrix_conjTranspose.matrix_mul continuous_cF)).neg
end WlocSk.NB
