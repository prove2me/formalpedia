-- Prove2me | solution 1 for LefebvreVariations.curve389a1_rank_ge_one
-- status  : ACCEPTED   (prove)
-- author  : @Songyang Zhang
-- created : 2026-12-11T02:40:46.89578+00:00
-- url     : https://prove2.me/submissions/0b155cd8-abe7-4971-9a44-404adf7da0c9

import Mathlib
import Theorems.hex_b0.hex_06.Thm_Rank2Sha_curve389a1_rank_ge_two

set_option autoImplicit false

theorem solution :
    1 ≤ Module.finrank ℤ ((⟨0, 1, 1, -2, 0⟩ : WeierstrassCurve ℚ).toAffine.Point) := by
  have h : 2 ≤ Module.finrank ℤ ((⟨0, 1, 1, -2, 0⟩ : WeierstrassCurve ℚ).toAffine.Point) :=
    Rank2Sha.curve389a1_rank_ge_two
  exact le_trans (by norm_num) h
