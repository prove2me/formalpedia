-- Prove2me | solution 1 for GlobalTheory.LatticeCount.one_add_norm_rpow_neg_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T12:04:59.420102+00:00
-- url     : https://prove2.me/submissions/c3552853-6907-4d1d-9b80-ce70a5fd7a18

import Mathlib
import Definitions.hex_64.hex_21.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TsumOneAddNormRpowNegLeEuclidean

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Metric Module
open scoped ENNReal
open GlobalTheory GlobalTheory.LatticeCount
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
namespace GlobalTheory.LatticeCount
theorem _root_.solution {s r : ℝ} (hs : 0 ≤ s) {x y : V} (hx : r ≤ ‖x‖)
    (hy : y ∈ ball x (r / 2)) :
    (1 + ‖x‖) ^ (-s) ≤ 2 ^ s * (1 + ‖y‖) ^ (-s) := by
  have hd : dist y x < r / 2 := mem_ball.mp hy
  rw [dist_eq_norm] at hd
  have h1 := norm_sub_norm_le y x
  have hx0 := norm_nonneg x
  have key : 1 + ‖y‖ ≤ 2 * (1 + ‖x‖) := by linarith
  have hpos : 0 < 1 + ‖y‖ := by positivity
  calc (1 + ‖x‖) ^ (-s) = 2 ^ s * (2 * (1 + ‖x‖)) ^ (-s) := by
        rw [Real.mul_rpow (by norm_num) (by positivity), ← mul_assoc, ← Real.rpow_add (by norm_num)]
        simp
    _ ≤ 2 ^ s * (1 + ‖y‖) ^ (-s) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hpos key (by linarith)) (by positivity)
end GlobalTheory.LatticeCount
