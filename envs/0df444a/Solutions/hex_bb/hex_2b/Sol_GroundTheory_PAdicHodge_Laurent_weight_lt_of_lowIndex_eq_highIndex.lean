-- Prove2me | solution 1 for GroundTheory.PAdicHodge.Laurent.weight_lt_of_lowIndex_eq_highIndex
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T06:50:01.82505+00:00
-- url     : https://prove2.me/submissions/f0649683-bc1c-4073-82dd-1ad9b2497ab3

import Mathlib
import Definitions.hex_7d.hex_1f.Def_GroundTheory_PAdicHodge_RobbaSeries
import Definitions.hex_41.hex_ba.Def_GroundTheory_PAdicHodge_HighIndexSingleZeroOne
import Definitions.hex_8e.hex_bb.Def_GroundTheory_PAdicHodge_RobbaBounded
import Definitions.hex_41.hex_d4.Def_GroundTheory_PAdicHodge_RobbaNewton
import Definitions.hex_94.hex_78.Def_GroundTheory_PAdicHodge_RobbaClosed
import Theorems.hex_a9.hex_3a.Thm_GroundTheory_PAdicHodge_Laurent_lowIndex_mem
import Theorems.hex_7b.hex_3b.Thm_GroundTheory_PAdicHodge_Laurent_weight_lt_of_highIndex_lt
import Theorems.hex_ab.hex_e2.Thm_GroundTheory_PAdicHodge_Laurent_weight_lt_of_lt_lowIndex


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
theorem _root_.solution (hρ : 0 < ρ) (h : ConvergesAt a ρ) (ha : a ≠ 0)
    (he : lowIndex a ρ = highIndex a ρ) (m : ℤ) (hm : m ≠ lowIndex a ρ) :
    ‖a m‖ * ρ ^ m < ‖a (lowIndex a ρ)‖ * ρ ^ (lowIndex a ρ) := by
  rw [show ‖a (lowIndex a ρ)‖ * ρ ^ (lowIndex a ρ) = gaussNorm a ρ from lowIndex_mem hρ h ha]
  rcases lt_or_gt_of_ne hm with hm | hm
  · exact weight_lt_of_lt_lowIndex hρ h ha hm
  · exact weight_lt_of_highIndex_lt hρ h ha (he ▸ hm)
end GroundTheory.PAdicHodge.Laurent
