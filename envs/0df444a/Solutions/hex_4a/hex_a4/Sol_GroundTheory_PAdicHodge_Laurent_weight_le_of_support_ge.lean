-- Prove2me | solution 1 for GroundTheory.PAdicHodge.Laurent.weight_le_of_support_ge
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T13:14:23.901696+00:00
-- url     : https://prove2.me/submissions/c8cbd509-dcc8-4f8a-96ec-4623103c0815

import Mathlib
import Definitions.hex_7d.hex_1f.Def_GroundTheory_PAdicHodge_RobbaSeries
import Definitions.hex_41.hex_ba.Def_GroundTheory_PAdicHodge_HighIndexSingleZeroOne
import Definitions.hex_8e.hex_bb.Def_GroundTheory_PAdicHodge_RobbaBounded
import Definitions.hex_41.hex_d4.Def_GroundTheory_PAdicHodge_RobbaNewton
import Definitions.hex_94.hex_78.Def_GroundTheory_PAdicHodge_RobbaClosed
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
variable {a b : ℤ → K} {ρ : ℝ}
namespace GroundTheory.PAdicHodge.Laurent
theorem _root_.solution {N : ℤ} (hsupp : ∀ n, n < N → a n = 0) {ρ' : ℝ} (hρ' : 0 < ρ')
    (hle : ρ' ≤ ρ) (n : ℤ) : ‖a n‖ * ρ' ^ n ≤ (‖a n‖ * ρ ^ n) * (ρ' / ρ) ^ N := by
  rcases le_or_gt N n with hn | hn
  · have hρ : 0 < ρ := hρ'.trans_le hle
    have h0 : 0 < ρ' / ρ := div_pos hρ' hρ
    have h1 : ρ' / ρ ≤ 1 := by rw [div_le_one hρ]; exact hle
    have h2 : (ρ' / ρ) ^ n ≤ (ρ' / ρ) ^ N := zpow_le_zpow_right_of_le_one₀ h0 h1 hn
    have e : ρ' ^ n = ρ ^ n * (ρ' / ρ) ^ n := by
      rw [div_zpow, mul_div_cancel₀ _ (zpow_ne_zero _ hρ.ne')]
    rw [e, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left h2 (by positivity)
  · simp [hsupp n hn]
end GroundTheory.PAdicHodge.Laurent
