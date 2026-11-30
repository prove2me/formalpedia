-- Prove2me | solution 1 for GroundTheory.PAdicHodge.Laurent.zpow_rpow_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T13:45:45.875328+00:00
-- url     : https://prove2.me/submissions/a962e25f-f6fa-47e0-9926-e630a5b1e31c

import Mathlib
import Definitions.hex_7d.hex_1f.Def_GroundTheory_PAdicHodge_RobbaSeries
import Definitions.hex_41.hex_ba.Def_GroundTheory_PAdicHodge_HighIndexSingleZeroOne
import Definitions.hex_8e.hex_bb.Def_GroundTheory_PAdicHodge_RobbaBounded
import Definitions.hex_41.hex_d4.Def_GroundTheory_PAdicHodge_RobbaNewton

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open Filter Topology Laurent
set_option linter.unusedSectionVars false
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
open GroundTheory.PAdicHodge.Laurent
variable {a b : ℤ → K} {ρ : ℝ}
namespace GroundTheory.PAdicHodge.Laurent
theorem _root_.solution {x : ℝ} (hx : 0 < x) (n : ℤ) (s : ℝ) : (x ^ s) ^ n = (x ^ n) ^ s := by
  rw [← Real.rpow_intCast, ← Real.rpow_intCast x n, ← Real.rpow_mul hx.le,
    ← Real.rpow_mul hx.le, mul_comm]
end GroundTheory.PAdicHodge.Laurent
