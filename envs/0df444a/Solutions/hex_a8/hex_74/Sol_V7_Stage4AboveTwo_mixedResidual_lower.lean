-- Prove2me | solution 1 for V7.Stage4AboveTwo.mixedResidual_lower
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T01:56:51.292053+00:00
-- url     : https://prove2.me/submissions/7ec4c23a-d085-40e4-97cc-7837e1d71c8c

import Definitions.hex_2d.hex_d3.Def_V7_Proofs_Stage4AboveTwo_Identity
import Definitions.hex_89.hex_91.Def_V7_Proofs_Stage4AboveTwo_PrimalResidual
import Theorems.hex_cb.hex_a0.Thm_V7_Stage4AboveTwo_scalar_power_deficit_le
import Theorems.hex_d6.hex_12.Thm_O3_Stage2RouteD_dualityMap_zero
import Theorems.hex_a1.hex_42.Thm_O3_lpNorm_neg
import Theorems.hex_6c.hex_88.Thm_O3_lpNorm_zero
import Theorems.hex_f1.hex_ab.Thm_O3_lpPower_neg
import Theorems.hex_ea.hex_cb.Thm_O3_lpPower_zero
import Theorems.hex_cf.hex_31.Thm_O3_pairing_neg_left
import Theorems.hex_b2.hex_5a.Thm_O3_pairing_neg_right
attribute [local simp] O3.Stage2RouteD.dualityMap_zero
attribute [local simp] O3.lpNorm_neg
attribute [local simp] O3.lpNorm_zero
attribute [local simp] O3.lpPower_neg
attribute [local simp] O3.lpPower_zero
attribute [local simp] O3.pairing_neg_left
attribute [local simp] O3.pairing_neg_right



set_option autoImplicit true
open V7 V7.Stage4AboveTwo
namespace V7.Stage4AboveTwo
theorem _root_.solution {p u d x y : ℝ} (hp : 2 < p)
    (hu : 0 < u) (hd : 0 ≤ d) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    u / 2 * x ^ (2 : ℕ) + aboveUniformConstant p * y ^ p - d * x * y ≥
      -(aboveErrorConstant p * (d ^ (2 : ℕ) / u) ^ (aboveErrorPower p)) := by
  let t := d ^ (2 : ℕ) / u
  have ht : 0 ≤ t := div_nonneg (sq_nonneg d) hu.le
  have hsquare : 0 ≤ (u * x - d * y) ^ (2 : ℕ) := sq_nonneg _
  have hquad : u / 2 * x ^ (2 : ℕ) - d * x * y ≥
      -(t / 2 * y ^ (2 : ℕ)) := by
    dsimp [t]
    field_simp [hu.ne']
    nlinarith
  have hscalar := scalar_power_deficit_le hp ht hy
  dsimp [t] at hscalar ⊢
  linarith
end V7.Stage4AboveTwo
