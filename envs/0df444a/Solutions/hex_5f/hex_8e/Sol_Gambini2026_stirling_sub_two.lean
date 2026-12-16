-- Prove2me | solution 1 for Gambini2026.stirling_sub_two
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T03:03:45.795959+00:00
-- url     : https://prove2.me/submissions/3255ded4-5e48-4ecf-ac14-23ac9fc04894

import Definitions.hex_de.hex_ec.Def_Gambini2026_Defs
import Mathlib
set_option autoImplicit false

set_option autoImplicit false

namespace Gambini2026

/-- `eS j r` is the `r`-th elementary symmetric value of `0, 1, …, j - 1`
(the coefficient of `t^r` in `∏_{i<j} (1 + i t)`). -/
theorem two_mul_choose_two (m : ℕ) : 2 * (m + 1).choose 2 = (m + 1) * m := by
  induction m with
  | zero => simp only [zero_add, Nat.choose_succ_self, mul_zero]
  | succ m ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right, mul_add, ih]
    ring

theorem stirling_sub_two_aux (m : ℕ) :
    24 * Nat.stirlingFirst (m + 2) m = (m + 2) * (m + 1) * m * (3 * m + 5) := by
  induction m with
  | zero => decide
  | succ m ih =>
    have hC := two_mul_choose_two (m + 1)
    rw [show m + 1 + 2 = (m + 2) + 1 by ring, Nat.stirlingFirst_succ_succ,
      Nat.stirlingFirst_succ_self_left]
    calc 24 * ((m + 2) * (m + 1 + 1).choose 2 + Nat.stirlingFirst (m + 2) m)
        = 12 * (m + 2) * (2 * (m + 1 + 1).choose 2) + 24 * Nat.stirlingFirst (m + 2) m := by ring
      _ = (m + 2 + 1) * (m + 1 + 1) * (m + 1) * (3 * (m + 1) + 5) := by rw [hC, ih]; ring

theorem stirling_sub_two_arch (N : ℕ) (hN : 2 ≤ N) :
    24 * Nat.stirlingFirst N (N - 2) = N * (N - 1) * (N - 2) * (3 * N - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 2 := ⟨N - 2, by omega⟩
  rw [Nat.add_sub_cancel, stirling_sub_two_aux,
    show m + 2 - 1 = m + 1 by omega, show 3 * (m + 2) - 1 = 3 * m + 5 by omega]


end Gambini2026



set_option linter.unreachableTactic false in
set_option linter.unusedTactic false in
set_option linter.unnecessarySeqFocus false in
open Gambini2026 in
theorem solution (N : ℕ) (hN : 2 ≤ N) :
    24 * Nat.stirlingFirst N (N - 2) = N * (N - 1) * (N - 2) * (3 * N - 1) := by
  apply Gambini2026.stirling_sub_two_arch <;> assumption
