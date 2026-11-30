-- Prove2me | solution 1 for GlobalTheory.one_div_succ_rpow_one_add_le_telescope
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T13:28:56.643636+00:00
-- url     : https://prove2.me/submissions/c17789c4-2144-4163-aaf0-a5ada1e671c6

import Mathlib
import Definitions.hex_fc.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ProdPrimesBelowInvOneSubOneDivRpowLe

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
theorem _root_.solution {s x : ℝ} (hs : 0 < s) (hx : 0 < x) :
    1 / (x + 1) ^ (1 + s) ≤ (1 / x ^ s - 1 / (x + 1) ^ s) / s := by
  have hx1 : 0 < x + 1 := by linarith
  have hq : 0 < (x + 1) / x := div_pos hx1 hx
  have h1 : 1 - ((x + 1) / x)⁻¹ ≤ Real.log ((x + 1) / x) := Real.one_sub_inv_le_log_of_pos hq
  have h2 : 1 - ((x + 1) / x)⁻¹ = 1 / (x + 1) := by field_simp; ring
  have h3 : 1 + s * (1 / (x + 1)) ≤ ((x + 1) / x) ^ s := by
    rw [Real.rpow_def_of_pos hq]
    have h4 := Real.add_one_le_exp (Real.log ((x + 1) / x) * s)
    have h5 : s * (1 / (x + 1)) ≤ Real.log ((x + 1) / x) * s := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (h2 ▸ h1) hs.le
    linarith
  rw [Real.div_rpow hx1.le hx.le] at h3
  rw [Real.rpow_add hx1, Real.rpow_one]
  have hA : 0 < x ^ s := Real.rpow_pos_of_pos hx _
  have hB : 0 < (x + 1) ^ s := Real.rpow_pos_of_pos hx1 _
  generalize x ^ s = A at *
  generalize (x + 1) ^ s = B at *
  rw [le_div_iff₀ hs]
  have h6 : (1 + s * (1 / (x + 1))) / B ≤ B / A / B := by gcongr
  have h7 : B / A / B = 1 / A := by field_simp
  have h8 : (1 + s * (1 / (x + 1))) / B = 1 / B + 1 / ((x + 1) * B) * s := by field_simp
  linarith
end GlobalTheory
