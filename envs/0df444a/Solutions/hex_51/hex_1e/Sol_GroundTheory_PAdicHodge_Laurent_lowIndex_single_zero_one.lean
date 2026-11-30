-- Prove2me | solution 1 for GroundTheory.PAdicHodge.Laurent.lowIndex_single_zero_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T13:00:39.463491+00:00
-- url     : https://prove2.me/submissions/fb95e9d2-d08c-44d3-93b1-a459f1f4bda4

import Mathlib
import Definitions.hex_7d.hex_1f.Def_GroundTheory_PAdicHodge_RobbaSeries
import Definitions.hex_41.hex_ba.Def_GroundTheory_PAdicHodge_HighIndexSingleZeroOne
import Theorems.hex_8e.hex_78.Thm_GroundTheory_PAdicHodge_Laurent_domSet_single_zero_one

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
variable (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
variable {K}
open GroundTheory.PAdicHodge.Laurent
namespace GroundTheory.PAdicHodge.Laurent
theorem _root_.solution {ρ : ℝ} (hρ : 0 < ρ) :
    lowIndex (Pi.single 0 (1 : K)) ρ = 0 := by
  rw [lowIndex, domSet_single_zero_one hρ, csInf_singleton]
end GroundTheory.PAdicHodge.Laurent
