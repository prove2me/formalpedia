-- Prove2me | solution 2 for WlocSk.NB.nilpotent_chart_matrix_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-30T14:21:46.825363+00:00
-- url     : https://prove2.me/submissions/85f58895-7c5d-47f2-af95-b719b4fec055

import Definitions.hex_f3.hex_98.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_DDMulApply
import Definitions.hex_3e.hex_b9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_NilpotentChartRightInverse
import Theorems.hex_9a.hex_1b.Thm_WlocSk_NB_bC_mk
import Theorems.hex_13.hex_c7.Thm_WlocSk_NB_bF_mk
import Theorems.hex_89.hex_f5.Thm_WlocSk_NB_cF_cA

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
theorem _root_.solution (x : CI k r → ℂ) (s : Fin r → ℝ) : mof (phi0 x s) = cM x s := by
  unfold mof phi0
  rw [bF_mk, bC_mk]
  unfold cC
  rw [← Matrix.mul_assoc, cF_cA, Matrix.one_mul]
end WlocSk.NB
