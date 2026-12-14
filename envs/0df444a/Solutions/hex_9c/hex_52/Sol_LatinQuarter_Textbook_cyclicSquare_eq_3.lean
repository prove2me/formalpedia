-- Prove2me | solution 3 for LatinQuarter.Textbook.cyclicSquare_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T06:33:37.32292+00:00
-- url     : https://prove2.me/submissions/6ae096e8-2ecb-4202-9a83-2b0562f9a879

module
public import Mathlib.SetTheory.Cardinal.Finite
public import Definitions.hex_d8.hex_3f.Def_LeanPool_LatinQuarter_Main
public import Definitions.hex_74.hex_19.Def_LeanPool_LatinQuarter_Parity
public import Definitions.hex_6a.hex_2f.Def_LeanPool_LatinQuarter_Textbook
set_option autoImplicit true
@[expose] public section
public section
open LatinQuarter LatinQuarter.Textbook
set_option maxHeartbeats 120000
theorem solution (n : ℕ) : cyclicSquare n = cyclic n := by
  try intros
  first | rfl | trivial | assumption | omega | ring | abel | norm_num | positivity | exact mul_self_nonneg _ | linarith | exact le_rfl | exact bot_le | decide | simp | simp_all
