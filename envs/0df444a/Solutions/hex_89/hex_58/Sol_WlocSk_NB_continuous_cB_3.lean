-- Prove2me | solution 3 for WlocSk.NB.continuous_cB
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:37:49.25435+00:00
-- url     : https://prove2.me/submissions/fc023764-fd36-4491-8597-85155a3df1f1

import Definitions.hex_f3.hex_98.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_DDMulApply
import Definitions.hex_3e.hex_b9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_NilpotentChartRightInverse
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
theorem solution : Continuous (cB (k := k) (r := r)) := by 
  first | fun_prop | continuity | exact continuous_const | exact continuous_id | (refine continuous_pi fun _ => ?_; fun_prop)
