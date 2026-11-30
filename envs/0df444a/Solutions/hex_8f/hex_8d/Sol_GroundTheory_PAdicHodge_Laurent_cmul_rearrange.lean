-- Prove2me | solution 1 for GroundTheory.PAdicHodge.Laurent.cmul_rearrange
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T13:26:24.116876+00:00
-- url     : https://prove2.me/submissions/e250913a-7d34-425b-aae5-d8a44a91598a

import Mathlib
import Definitions.hex_7d.hex_1f.Def_GroundTheory_PAdicHodge_RobbaSeries
import Definitions.hex_41.hex_ba.Def_GroundTheory_PAdicHodge_HighIndexSingleZeroOne
import Definitions.hex_8e.hex_bb.Def_GroundTheory_PAdicHodge_RobbaBounded
import Definitions.hex_41.hex_d4.Def_GroundTheory_PAdicHodge_RobbaNewton
import Definitions.hex_94.hex_78.Def_GroundTheory_PAdicHodge_RobbaClosed
import Theorems.hex_97.hex_b1.Thm_GroundTheory_PAdicHodge_Laurent_cmul_assoc
import Theorems.hex_35.hex_41.Thm_GroundTheory_PAdicHodge_Laurent_cmul_comm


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
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
open GroundTheory.PAdicHodge.Laurent
variable {a b : ℤ → K} {ρ : ℝ}
namespace GroundTheory.PAdicHodge.Laurent
theorem _root_.solution (hρ : 0 < ρ) {A B C W : ℤ → K} (hA : ConvergesAt A ρ)
    (hB : ConvergesAt B ρ) (hC : ConvergesAt C ρ) (hW : ConvergesAt W ρ) :
    cmul (cmul A B) (cmul C W) = cmul (cmul A C) (cmul B W) := by
  rw [cmul_assoc hρ hA hB (hC.cmul hρ hW), ← cmul_assoc hρ hB hC hW, cmul_comm B C,
    cmul_assoc hρ hC hB hW, ← cmul_assoc hρ hA hC (hB.cmul hρ hW)]
end GroundTheory.PAdicHodge.Laurent
