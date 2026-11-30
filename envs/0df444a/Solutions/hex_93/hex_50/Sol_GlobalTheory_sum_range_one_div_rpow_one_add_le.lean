-- Prove2me | solution 1 for GlobalTheory.sum_range_one_div_rpow_one_add_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T13:41:09.22613+00:00
-- url     : https://prove2.me/submissions/027919ab-50f6-421f-8458-cd32f095d5fc

import Mathlib
import Definitions.hex_fc.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ProdPrimesBelowInvOneSubOneDivRpowLe
import Theorems.hex_a4.hex_0f.Thm_GlobalTheory_one_div_succ_rpow_one_add_le_telescope

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution {s : ℝ} (hs : 0 < s) (k : ℕ) :
    ∑ n ∈ Finset.range (k + 2), 1 / (n : ℝ) ^ (1 + s)
      ≤ 1 + (1 - 1 / ((k : ℝ) + 1) ^ s) / s := by
  induction k with
  | zero =>
    have : (1 + s) ≠ 0 := by linarith
    simp [Finset.sum_range_succ, Real.zero_rpow this]
  | succ k ih =>
    rw [show k + 1 + 2 = (k + 2) + 1 from rfl, Finset.sum_range_succ]
    have h := one_div_succ_rpow_one_add_le_telescope (x := (k : ℝ) + 1) hs (by positivity)
    have e : ((k + 2 : ℕ) : ℝ) = (k : ℝ) + 1 + 1 := by push_cast; ring
    have e' : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
    rw [e, e']
    have : (1 - 1 / ((k : ℝ) + 1 + 1) ^ s) / s = (1 - 1 / ((k : ℝ) + 1) ^ s) / s
        + (1 / ((k : ℝ) + 1) ^ s - 1 / ((k : ℝ) + 1 + 1) ^ s) / s := by ring
    linarith
end GlobalTheory
