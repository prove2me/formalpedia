-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.two_knot_target_upper
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-15T02:25:47.04029+00:00
-- url     : https://prove2.me/submissions/303663d8-2de6-460d-8677-0e2607b95000

import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Theorems.hex_87.hex_1d.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_two_knot_covariance
import Theorems.hex_3e.hex_bb.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_two_knot_product_lower
import Theorems.hex_d4.hex_91.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_two_knot_common_angular_nonneg
import Theorems.hex_af.hex_d4.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_two_knot_affine_multiplier_order

open HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

theorem solution {a b L0 L1 ell S E : ℝ}
    (hab : a+b=1) (hS : 1 ≤ S) (hell : ell ≤ a*L0+b*L1) :
    a*((2-L0)*S+L0+E)+b*((2-L1)*S+L1+E) ≤ (2-ell)*S+ell+E := by
  have he : a*((2-L0)*S+L0+E)+b*((2-L1)*S+L1+E) =
      (2-ell)*S+ell+E - (a*L0+b*L1-ell)*(S-1) := by
    rw [show b=1-a by linarith only [hab]]
    ring
  rw [he]
  exact sub_le_self _ (mul_nonneg (sub_nonneg.mpr hell) (sub_nonneg.mpr hS))
