-- Prove2me | solution 1 for Mendonca2026.card_cls_binary
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T07:50:08.049633+00:00
-- url     : https://prove2.me/submissions/b23a762d-2e5d-4079-af3c-15ea0201e9f4

import Mathlib
import Definitions.hex_81.hex_21.Def_Mendonca2026_Defs
set_option autoImplicit false

set_option autoImplicit false

open Mendonca2026

namespace Mendonca2026

theorem card_cls_succ (q N : ℕ) :
    Fintype.card (Cls q (N + 1)) = 2 * (Fintype.card (Cls q N)).multichoose q := by
  let _ := instDecEqCls q N
  rw [show Fintype.card (Cls q (N + 1)) = Fintype.card Op * Fintype.card (Sym (Cls q N) q) from
    Fintype.card_prod _ _, Sym.card_sym_eq_multichoose]
  rfl

theorem card_cls_binary_arch (N : ℕ) :
    Fintype.card (Cls 2 (N + 1)) = Fintype.card (Cls 2 N) * (Fintype.card (Cls 2 N) + 1) ∧
      (Fintype.card (Cls 2 0) = 1 ∧ Fintype.card (Cls 2 1) = 2 ∧ Fintype.card (Cls 2 2) = 6 ∧
        Fintype.card (Cls 2 3) = 42 ∧ Fintype.card (Cls 2 4) = 1806) := by
  have key : ∀ n, Fintype.card (Cls 2 (n + 1)) =
      Fintype.card (Cls 2 n) * (Fintype.card (Cls 2 n) + 1) := by
    intro n
    rw [card_cls_succ, Nat.multichoose_eq, Nat.choose_two_right]
    set t := Fintype.card (Cls 2 n)
    rw [show t + 2 - 1 = t + 1 by omega, show t + 1 - 1 = t by omega, mul_comm (t + 1) t]
    exact Nat.mul_div_cancel' (Nat.even_mul_succ_self t).two_dvd
  have h0 : Fintype.card (Cls 2 0) = 1 := rfl
  have h1 : Fintype.card (Cls 2 1) = 2 := by rw [key, h0]
  have h2 : Fintype.card (Cls 2 2) = 6 := by rw [key, h1]
  have h3 : Fintype.card (Cls 2 3) = 42 := by rw [key, h2]
  exact ⟨key N, h0, h1, h2, h3, by rw [key, h3]⟩

end Mendonca2026



set_option linter.unreachableTactic false in
set_option linter.unusedTactic false in
set_option linter.unnecessarySeqFocus false in
open Mendonca2026 in
theorem solution (N : ℕ) :
    Fintype.card (Cls 2 (N + 1)) = Fintype.card (Cls 2 N) * (Fintype.card (Cls 2 N) + 1) ∧
      (Fintype.card (Cls 2 0) = 1 ∧ Fintype.card (Cls 2 1) = 2 ∧ Fintype.card (Cls 2 2) = 6 ∧
        Fintype.card (Cls 2 3) = 42 ∧ Fintype.card (Cls 2 4) = 1806) := by
  apply Mendonca2026.card_cls_binary_arch <;> assumption
