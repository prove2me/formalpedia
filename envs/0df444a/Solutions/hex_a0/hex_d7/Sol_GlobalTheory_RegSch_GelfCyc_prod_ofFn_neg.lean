-- Prove2me | solution 1 for GlobalTheory.RegSch.GelfCyc.prod_ofFn_neg
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:09:20.00707+00:00
-- url     : https://prove2.me/submissions/ae44ca53-23e9-4a61-bd90-c74ce674c229

import Mathlib

set_option autoImplicit false

variable {A : Type} [Ring A] [Algebra ℂ A]

theorem solution : ∀ (m : ℕ) (g : Fin m → A),
    (List.ofFn fun a => -g a).prod = (-1 : ℂ) ^ m • (List.ofFn g).prod
  | 0, _ => by simp
  | m + 1, g => by
    rw [List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons, solution m fun a => g a.succ, pow_succ]
    simp
