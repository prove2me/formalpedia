-- Prove2me | solution 1 for GlobalTheory.PhiGam.Model.sg_sharp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T01:11:55.495595+00:00
-- url     : https://prove2.me/submissions/c3f8f182-a9fa-4818-865d-d3477ee75a7a

import Mathlib
import Definitions.hex_5d.hex_49.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_PowerSeriesOneAddConstMulXMulInv
import Definitions.hex_5a.hex_4f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LatticeMembershipByPowerSeries

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PhiGam GlobalTheory.PhiGam.Model
open scoped LaurentSeries PowerSeries
open GlobalTheory.PhiGam
namespace GlobalTheory.PhiGam.Model
theorem _root_.solution : sg 5 (fun _ : ZMod 3 => 4) 0 = 1 := by
  unfold sg
  simp only [Nat.cast_ofNat]
  have h : (∑' j : ℕ, (4 : ℝ) / 5 ^ (j + 1)) = 1 := by
    have e : ∀ j : ℕ, (4 : ℝ) / 5 ^ (j + 1) = 4 / 5 * (5⁻¹ : ℝ) ^ j := fun j => by
      rw [pow_succ, mul_comm ((5 : ℝ) ^ j) 5, ← div_div, div_eq_mul_inv _ ((5 : ℝ) ^ j), ← inv_pow]
    simp_rw [e]
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  rw [h]
  simp
end GlobalTheory.PhiGam.Model
