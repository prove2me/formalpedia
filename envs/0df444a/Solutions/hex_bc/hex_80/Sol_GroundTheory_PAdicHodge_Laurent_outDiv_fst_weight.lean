-- Prove2me | solution 1 for GroundTheory.PAdicHodge.Laurent.outDiv_fst_weight
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T18:57:49.386443+00:00
-- url     : https://prove2.me/submissions/168bbd38-0334-4a4d-a6fe-27da961c7013

import Mathlib
import Definitions.hex_7d.hex_1f.Def_GroundTheory_PAdicHodge_RobbaSeries
import Definitions.hex_41.hex_ba.Def_GroundTheory_PAdicHodge_HighIndexSingleZeroOne
import Definitions.hex_8e.hex_bb.Def_GroundTheory_PAdicHodge_RobbaBounded
import Definitions.hex_41.hex_d4.Def_GroundTheory_PAdicHodge_RobbaNewton
import Definitions.hex_94.hex_78.Def_GroundTheory_PAdicHodge_RobbaClosed
import Definitions.hex_84.hex_ea.Def_GroundTheory_PAdicHodge_RobbaDivision
import Theorems.hex_db.hex_e2.Thm_GroundTheory_PAdicHodge_Laurent_rev_apply
import Theorems.hex_b9.hex_3e.Thm_GroundTheory_PAdicHodge_Laurent_rev_rev
import Theorems.hex_c6.hex_08.Thm_GroundTheory_PAdicHodge_Laurent_norm_add_mul_le_max
import Theorems.hex_5c.hex_35.Thm_GroundTheory_PAdicHodge_Laurent_outDiv_snd_weight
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


attribute [local simp] GroundTheory.PAdicHodge.Laurent.rev_apply
attribute [local simp] GroundTheory.PAdicHodge.Laurent.rev_rev

set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open Filter Topology
set_option linter.unusedSectionVars false
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
open GroundTheory.PAdicHodge.Laurent
variable {P : ℤ → K} {L H : ℤ}
variable {τ : ℝ}
namespace GroundTheory.PAdicHodge.Laurent
theorem _root_.solution (hτ : 0 < τ) (hPH : P H ≠ 0)
    (hout : ∀ i, ‖P i‖ * τ ^ i ≤ ‖P H‖ * τ ^ H) (k : ℕ) :
    ∀ j, ‖(outDiv P H k).1 j‖ * τ ^ j * (‖P H‖ * τ ^ H) ≤ τ ^ (H + k) := by
  have hPH' : 0 < ‖P H‖ := norm_pos_iff.2 hPH
  induction k with
  | zero =>
    intro j
    simp only [outDiv, Nat.cast_zero, add_zero]
    by_cases hj : j = 0
    · subst hj; simp only [Pi.single_eq_same, norm_inv, zpow_zero, mul_one]
      rw [← mul_assoc, inv_mul_cancel₀ hPH'.ne', one_mul]
    · rw [Pi.single_eq_of_ne hj, norm_zero, zero_mul, zero_mul]; positivity
  | succ k ih =>
    intro j
    simp only [outDiv, Pi.add_apply, shift]
    have e : τ ^ (H + ((k + 1 : ℕ) : ℤ)) = τ ^ (H + k) * τ := by
      rw [← zpow_add_one₀ hτ.ne']; congr 1; push_cast; ring
    rw [e, mul_assoc]
    refine (norm_add_mul_le_max _ _ (by positivity)).trans (max_le ?_ ?_)
    · have := ih (j - 1)
      calc ‖(outDiv P H k).1 (j - 1)‖ * (τ ^ j * (‖P H‖ * τ ^ H))
          = ‖(outDiv P H k).1 (j - 1)‖ * τ ^ (j - 1) * (‖P H‖ * τ ^ H) * τ := by
            rw [show τ ^ j = τ ^ (j - 1) * τ by rw [← zpow_add_one₀ hτ.ne', sub_add_cancel]]
            ring
        _ ≤ τ ^ (H + k) * τ := mul_le_mul_of_nonneg_right this hτ.le
    · by_cases hj : j = 0
      · subst hj
        simp only [Pi.single_eq_same, norm_div, zpow_zero, one_mul]
        have h1 := outDiv_snd_weight hτ hPH hout k (H - 1)
        calc ‖(outDiv P H k).2 (H - 1)‖ / ‖P H‖ * (‖P H‖ * τ ^ H)
            = ‖(outDiv P H k).2 (H - 1)‖ * τ ^ (H - 1) * τ := by
              rw [show τ ^ H = τ ^ (H - 1) * τ by rw [← zpow_add_one₀ hτ.ne', sub_add_cancel]]
              field_simp
          _ ≤ τ ^ (H + k) * τ := mul_le_mul_of_nonneg_right h1 hτ.le
      · rw [Pi.single_eq_of_ne hj, norm_zero, zero_mul]; positivity
end GroundTheory.PAdicHodge.Laurent
