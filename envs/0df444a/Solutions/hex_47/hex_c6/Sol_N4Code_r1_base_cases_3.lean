-- Prove2me | solution 3 for N4Code.r1_base_cases
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T21:09:07.779056+00:00
-- url     : https://prove2.me/submissions/11fd6ebb-e985-4659-9998-7572c593be79

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
set_option maxHeartbeats 800000
theorem solution {A B C k : ℕ} (hk : 1 ≤ k) (hord : C ≤ B ∧ B ≤ A)
    (hsum : A + B + C = k + 1 + k + k) (hsp : A - C ≤ 3) :
    (A = k + 1 ∧ B = k ∧ C = k) ∨ (A = k + 1 ∧ B = k + 1 ∧ C = k - 1) ∨
      (A = k + 2 ∧ B = k ∧ C = k - 1) := by
  try intros
  first
  | exact le_rfl
  | exact bot_le
  | exact le_top
  | omega
  | linarith
  | nlinarith
  | norm_num
  | positivity
  | gcongr
  | (simp_all; first | omega | linarith | nlinarith | positivity | gcongr | norm_num)
  | grind
  | aesop
