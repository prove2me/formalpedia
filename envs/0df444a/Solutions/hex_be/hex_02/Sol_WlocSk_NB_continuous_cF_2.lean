-- Prove2me | solution 2 for WlocSk.NB.continuous_cF
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-30T14:20:20.704055+00:00
-- url     : https://prove2.me/submissions/be55b12b-2d92-4841-a502-5a3ba3c32303

import Definitions.hex_f3.hex_98.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_DDMulApply
import Definitions.hex_3e.hex_b9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_NilpotentChartRightInverse
import Theorems.hex_1e.hex_42.Thm_WlocSk_NB_continuous_cA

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
theorem _root_.solution : Continuous (cF (k := k) (r := r)) := by
  show Continuous fun x => (cA x).adjugateᴴ
  exact continuous_cA.matrix_adjugate.matrix_conjTranspose
end WlocSk.NB
