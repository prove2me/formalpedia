-- Prove2me | solution 1 for GlobalTheory.eq_zero_of_isNilpotent_of_exp_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T12:52:03.417913+00:00
-- url     : https://prove2.me/submissions/57b2d4c4-5f95-43bd-9ae6-2f04f68d489c

import Mathlib
import Definitions.hex_dd.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NilpotentExpInjectiveCommuting

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open Finset
namespace GlobalTheory
theorem _root_.solution {A : Type} [Ring A] [Algebra ℚ A] {m : A}
    (hm : IsNilpotent m) (h : IsNilpotent.exp m = 1) : m = 0 := by
  obtain ⟨k, hk⟩ := hm
  have hk2 : m ^ (k + 2) = 0 := pow_eq_zero_of_le (by omega) hk
  let v : A := ∑ i ∈ range k, (((i + 2).factorial : ℚ)⁻¹) • m ^ i
  let w : A := ∑ i ∈ range (k + 1), (((i + 1).factorial : ℚ)⁻¹) • m ^ i
  have hw : w = 1 + m * v := by
    simp only [w, v]
    rw [sum_range_succ', mul_sum, add_comm]
    congr 1
    · simp
    · refine sum_congr rfl fun i _ => ?_
      rw [mul_smul_comm, ← pow_succ']
  have hcomm : Commute m v :=
    Commute.sum_right _ _ _ fun i _ => ((Commute.refl m).pow_right i).smul_right _
  have hnil : IsNilpotent (m * v) := by
    first
      | exact hcomm.isNilpotent_mul_right ⟨k, hk⟩
      | exact hcomm.symm.isNilpotent_mul_left ⟨k, hk⟩
      | exact hcomm.isNilpotent_mul_left ⟨k, hk⟩
  have hunit : IsUnit w := hw ▸ hnil.isUnit_one_add
  have hmw : m * w = 0 := by
    rw [IsNilpotent.exp_eq_sum hk2, sum_range_succ'] at h
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul,
      add_eq_right] at h
    rw [← h]
    simp only [w]
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_smul_comm, ← pow_succ']

  exact hunit.mul_left_eq_zero.mp hmw
end GlobalTheory
