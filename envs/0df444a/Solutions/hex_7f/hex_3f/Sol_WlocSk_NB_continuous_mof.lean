-- Prove2me | solution 1 for WlocSk.NB.continuous_mof
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T15:44:24.343127+00:00
-- url     : https://prove2.me/submissions/9347a5e1-dd4e-47e7-8f14-b57e0d524502

import Definitions.hex_f3.hex_98.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_DDMulApply
import Definitions.hex_3e.hex_b9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_NilpotentChartRightInverse
import Theorems.hex_5d.hex_35.Thm_WlocSk_NB_continuous_bF
import Theorems.hex_83.hex_29.Thm_WlocSk_NB_continuous_bC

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
theorem _root_.solution : Continuous (mof (k := k) (r := r)) := by
  show Continuous fun g : Mx k r => (bF g)ᴴ * bC g
  exact continuous_bF.matrix_conjTranspose.matrix_mul continuous_bC
end WlocSk.NB
