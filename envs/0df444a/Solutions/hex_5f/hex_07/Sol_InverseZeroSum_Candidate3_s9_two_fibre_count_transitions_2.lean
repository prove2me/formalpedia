-- Prove2me | solution 2 for InverseZeroSum.Candidate3.s9_two_fibre_count_transitions
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T21:07:50.56658+00:00
-- url     : https://prove2.me/submissions/f07064cc-515d-4bae-9c30-f847aa299e93

module
public import Mathlib
public import Definitions.hex_4b.hex_2a.Def_InverseZeroSum_Candidate3
set_option autoImplicit true
@[expose] public section
public section
open InverseZeroSum InverseZeroSum.Candidate3
set_option maxHeartbeats 500000
theorem solution
    (p q : ℕ) (hp : p + 1 ≤ 2) (hq : 1 ≤ q) (hq2 : q ≤ 2)
    (hBefore : p = 1 → q ≠ 1)
    (hAfter : p + 1 = 1 → q - 1 ≠ 1) :
    (p = 0 ∧ q = 1) ∨ (p = 1 ∧ q = 2) := by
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
