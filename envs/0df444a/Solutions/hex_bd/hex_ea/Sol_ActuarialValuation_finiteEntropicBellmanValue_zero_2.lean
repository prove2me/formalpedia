-- Prove2me | solution 2 for ActuarialValuation.finiteEntropicBellmanValue_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:25:36.893641+00:00
-- url     : https://prove2.me/submissions/5d08f540-92bd-4dc7-8e71-25880d8a9639

import Mathlib
import Definitions.hex_77.hex_1e.Def_actuarial_finiteEntropicBellmanValue
open ActuarialValuation
theorem solution {S A : Type*}
  [Fintype S] [Fintype A] [Nonempty A]
  (P : S → A → S → ℝ)
  (cost : S → A → S → ℝ) (beta gamma : ℝ)
  (terminal : S → ℝ) (s : S) :
  finiteEntropicBellmanValue P cost beta gamma terminal 0 s =
    terminal s := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold finiteEntropicBellmanValue; try unfold cost; try unfold beta; first | rfl | simp_all | ring | omega | grind | aesop)
