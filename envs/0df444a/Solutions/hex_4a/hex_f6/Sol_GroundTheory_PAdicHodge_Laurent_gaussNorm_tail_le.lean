-- Prove2me | solution 1 for GroundTheory.PAdicHodge.Laurent.gaussNorm_tail_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T13:45:18.09075+00:00
-- url     : https://prove2.me/submissions/6ef75bc6-5e0d-4be5-943c-8bb2462eed1f

import Mathlib
import Definitions.hex_7d.hex_1f.Def_GroundTheory_PAdicHodge_RobbaSeries
import Definitions.hex_41.hex_ba.Def_GroundTheory_PAdicHodge_HighIndexSingleZeroOne
import Definitions.hex_8e.hex_bb.Def_GroundTheory_PAdicHodge_RobbaBounded
import Definitions.hex_41.hex_d4.Def_GroundTheory_PAdicHodge_RobbaNewton
import Definitions.hex_94.hex_78.Def_GroundTheory_PAdicHodge_RobbaClosed
import Definitions.hex_b7.hex_1a.Def_GroundTheory_PAdicHodge_RobbaMittagLeffler
import Theorems.hex_7a.hex_3c.Thm_GroundTheory_PAdicHodge_Laurent_gaussNorm_le
import Theorems.hex_62.hex_ab.Thm_GroundTheory_PAdicHodge_Robba_coeff_single
import Theorems.hex_c4.hex_28.Thm_GroundTheory_PAdicHodge_Robba_single_zero_one
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.PAdicHodge.Robba.coeff_single
attribute [local simp] GroundTheory.PAdicHodge.Robba.single_zero_one



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open Filter Topology Laurent
set_option linter.unusedSectionVars false
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
open GroundTheory.PAdicHodge.Laurent
variable {a : ℤ → K}
namespace GroundTheory.PAdicHodge.Laurent
theorem _root_.solution {ρ : ℝ} (hρ : 0 < ρ) {M : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ n : ℤ, (M : ℤ) < |n| → ‖a n‖ * ρ ^ n ≤ ε) :
    gaussNorm (a - trunc a (Set.Icc (-(M : ℤ)) M)) ρ ≤ ε :=
  gaussNorm_le fun n => by
    by_cases hn : (M : ℤ) < |n|
    · have hnot : n ∉ Set.Icc (-(M : ℤ)) M := fun hm => by
        simp only [Set.mem_Icc] at hm; rcases lt_abs.1 hn with h' | h' <;> omega
      simp only [Pi.sub_apply, trunc, Set.indicator_of_notMem hnot, sub_zero]
      exact h n hn
    · have hm : n ∈ Set.Icc (-(M : ℤ)) M := by
        simp only [Set.mem_Icc]; rw [not_lt, abs_le] at hn; exact hn
      simp [trunc, Set.indicator_of_mem hm, hε]
end GroundTheory.PAdicHodge.Laurent
