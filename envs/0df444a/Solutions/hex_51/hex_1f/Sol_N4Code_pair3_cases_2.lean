-- Prove2me | solution 2 for N4Code.pair3_cases
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T21:01:59.256204+00:00
-- url     : https://prove2.me/submissions/3386044c-0021-4372-ba42-f959db7df370

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
set_option maxHeartbeats 800000
theorem solution {s5 s6 : ℕ} (h5 : s5 = 3 ∨ s5 = 5 ∨ s5 = 6)
    (h6 : s6 = 3 ∨ s6 = 5 ∨ s6 = 6) (h56 : s5 ≠ s6) :
    (s5 = 3 ∧ s6 = 5) ∨ (s5 = 3 ∧ s6 = 6) ∨ (s5 = 5 ∧ s6 = 3) ∨
    (s5 = 5 ∧ s6 = 6) ∨ (s5 = 6 ∧ s6 = 3) ∨ (s5 = 6 ∧ s6 = 5) := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
