-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.two_knot_affine_multiplier_order
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-15T02:25:06.41841+00:00
-- url     : https://prove2.me/submissions/d9533683-04aa-4c52-b1eb-e06ab69d1bb0

import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Theorems.hex_87.hex_1d.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_two_knot_covariance
import Theorems.hex_3e.hex_bb.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_two_knot_product_lower
import Theorems.hex_d4.hex_91.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_two_knot_common_angular_nonneg

open HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

theorem solution {t0 t1 d c L0 L1 : ℝ}
    (hd : 0 ≤ d) (ht : t0 ≤ t1) (hL : L0 ≤ L1) :
    0 ≤ ((t0*d+c)-(t1*d+c))*(L0-L1) := by
  have hM : t0*d+c ≤ t1*d+c := add_le_add (mul_le_mul_of_nonneg_right ht hd) le_rfl
  exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hM) (sub_nonpos.mpr hL)
