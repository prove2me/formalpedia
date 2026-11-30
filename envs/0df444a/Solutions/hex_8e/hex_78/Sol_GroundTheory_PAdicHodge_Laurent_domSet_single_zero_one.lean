-- Prove2me | solution 1 for GroundTheory.PAdicHodge.Laurent.domSet_single_zero_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T12:43:04.736579+00:00
-- url     : https://prove2.me/submissions/3d6b4c35-1069-4656-8a58-93f511d10779

import Mathlib
import Definitions.hex_7d.hex_1f.Def_GroundTheory_PAdicHodge_RobbaSeries
import Definitions.hex_41.hex_ba.Def_GroundTheory_PAdicHodge_HighIndexSingleZeroOne
import Theorems.hex_58.hex_14.Thm_GroundTheory_PAdicHodge_Laurent_gaussNorm_single_zero_one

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
    domSet (Pi.single 0 (1 : K)) ρ = {0} := by
  ext n
  simp only [domSet, Set.mem_setOf_eq, gaussNorm_single_zero_one hρ, Set.mem_singleton_iff]
  by_cases hn : n = 0
  · subst hn; simp
  · simp [Pi.single_apply, hn]
end GroundTheory.PAdicHodge.Laurent
