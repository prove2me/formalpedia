-- Prove2me | solution 1 for Auto.aux_whitney_normalizer_antitone
-- status  : ACCEPTED   (prove)
-- author  : @DerDachDecker
-- created : 2026-11-30T00:52:30.317105+00:00
-- url     : https://prove2.me/submissions/df723c35-3844-4fae-839c-67825d00641a

import Mathlib
set_option autoImplicit false
open MeasureTheory Set
open scoped BigOperators ENNReal NNReal
noncomputable section

theorem solution{n J K : ℕ} (hn : 2 ≤ n)
    (hK : 0 < K) (hKJ : K ≤ J) :
    min 1 (Real.rpow (J : ℝ)
      (-1 + (2 : ℝ) ^ ((1 : ℤ) - (n : ℤ) + 1))) ≤
      min 1 (Real.rpow (K : ℝ)
        (-1 + (2 : ℝ) ^ ((1 : ℤ) - (n : ℤ) + 1))) := by
  have he : (-1 + (2 : ℝ) ^ ((1 : ℤ) - (n : ℤ) + 1)) ≤ 0 := by
    have : (2 : ℝ) ^ ((1 : ℤ) - (n : ℤ) + 1) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
    linarith
  apply min_le_min le_rfl
  show (J : ℝ) ^ (-1 + (2 : ℝ) ^ ((1 : ℤ) - (n : ℤ) + 1)) ≤ (K : ℝ) ^ (-1 + (2 : ℝ) ^ ((1 : ℤ) - (n : ℤ) + 1))
  exact Real.rpow_le_rpow_of_nonpos (by exact_mod_cast hK) (by exact_mod_cast hKJ) he
