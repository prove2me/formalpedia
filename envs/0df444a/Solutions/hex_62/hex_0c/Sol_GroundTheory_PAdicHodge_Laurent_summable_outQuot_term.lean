-- Prove2me | solution 1 for GroundTheory.PAdicHodge.Laurent.summable_outQuot_term
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T20:22:26.561614+00:00
-- url     : https://prove2.me/submissions/250c4eff-16ee-48bb-b678-7db25d002bc3

import Mathlib
import Definitions.hex_7d.hex_1f.Def_GroundTheory_PAdicHodge_RobbaSeries
import Definitions.hex_41.hex_ba.Def_GroundTheory_PAdicHodge_HighIndexSingleZeroOne
import Definitions.hex_8e.hex_bb.Def_GroundTheory_PAdicHodge_RobbaBounded
import Definitions.hex_41.hex_d4.Def_GroundTheory_PAdicHodge_RobbaNewton
import Definitions.hex_94.hex_78.Def_GroundTheory_PAdicHodge_RobbaClosed
import Definitions.hex_84.hex_ea.Def_GroundTheory_PAdicHodge_RobbaDivision
import Theorems.hex_46.hex_ca.Thm_GroundTheory_PAdicHodge_Laurent_tendsto_weight_shift
import Theorems.hex_84.hex_06.Thm_GroundTheory_PAdicHodge_Laurent_norm_outDiv_fst_le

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
variable {P : ℤ → K} {L H : ℤ} {τ : ℝ}
variable {h : ℤ → K}
namespace GroundTheory.PAdicHodge.Laurent
theorem _root_.solution (hτ : 0 < τ) (hPH : P H ≠ 0)
    (hout : ∀ i, ‖P i‖ * τ ^ i ≤ ‖P H‖ * τ ^ H) (hh : ConvergesAt h τ) (j : ℤ) :
    Summable fun k : ℕ => h (H + k) * (outDiv P H k).1 j := by
  refine NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero ?_
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have := (tendsto_weight_shift (H := H) hh).div_const (τ ^ j * (‖P H‖ * τ ^ H))
  rw [zero_div] at this
  exact squeeze_zero (fun _ => norm_nonneg _) (norm_outDiv_fst_le hτ hPH hout · j) this
end GroundTheory.PAdicHodge.Laurent
