-- Prove2me | solution 1 for YM247.sun_sphere_dimension_sum
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-12T15:21:37.420006+00:00
-- url     : https://prove2.me/submissions/68ec309b-c975-4789-ac1d-165b1f933260

import Definitions.hex_1e.hex_08.Def_Core_8FR9F1

set_option maxRecDepth 200000
open YM247
theorem solution (N : Nat) (hN : N ≥ 2) :
    sumOddFrom3 N = N * N - 1 := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 2 := ⟨N - 2, by omega⟩
  clear hN
  induction n with
  | zero => decide
  | succ n ih =>
    show sumOddFrom3 (n + 2) + (2 * (n + 1 + 2) - 1) = (n + 1 + 2) * (n + 1 + 2) - 1
    rw [ih]
    have e : (n + 1 + 2) * (n + 1 + 2) = (n + 2) * (n + 2) + 2 * n + 5 := by grind
    have : 1 ≤ (n + 2) * (n + 2) := Nat.mul_le_mul (by omega : 1 ≤ n + 2) (by omega : 1 ≤ n + 2)
    omega
