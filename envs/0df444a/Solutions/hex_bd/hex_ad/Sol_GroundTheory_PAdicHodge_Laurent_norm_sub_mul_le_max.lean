-- Prove2me | solution 1 for GroundTheory.PAdicHodge.Laurent.norm_sub_mul_le_max
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T17:34:08.819269+00:00
-- url     : https://prove2.me/submissions/3879e9a3-8eab-4597-bd86-975a8be850bc

import Mathlib
import Definitions.hex_7d.hex_1f.Def_GroundTheory_PAdicHodge_RobbaSeries
import Definitions.hex_41.hex_ba.Def_GroundTheory_PAdicHodge_HighIndexSingleZeroOne
import Definitions.hex_8e.hex_bb.Def_GroundTheory_PAdicHodge_RobbaBounded
import Definitions.hex_41.hex_d4.Def_GroundTheory_PAdicHodge_RobbaNewton
import Definitions.hex_94.hex_78.Def_GroundTheory_PAdicHodge_RobbaClosed
import Definitions.hex_84.hex_ea.Def_GroundTheory_PAdicHodge_RobbaDivision
import Theorems.hex_c6.hex_08.Thm_GroundTheory_PAdicHodge_Laurent_norm_add_mul_le_max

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
open Filter Topology
set_option linter.unusedSectionVars false
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
open GroundTheory.PAdicHodge.Laurent
namespace GroundTheory.PAdicHodge.Laurent
theorem _root_.solution (x y : K) {w : ℝ} (hw : 0 ≤ w) :
    ‖x - y‖ * w ≤ max (‖x‖ * w) (‖y‖ * w) := by
  rw [sub_eq_add_neg, ← norm_neg y]
  exact norm_add_mul_le_max x (-y) hw
end GroundTheory.PAdicHodge.Laurent
