-- Prove2me | solution 1 for NazarovShcheglovaSharp.T50_universal_constant_recurrence
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T16:30:27.408036+00:00
-- url     : https://prove2.me/submissions/7fb84aee-fc27-4463-a584-479d09d57085

import Definitions.hex_9e.hex_2a.Def_NazarovShcheglovaSharp_9VGA5B

open NazarovShcheglovaSharp

theorem solution (n : Nat) (hn : 2 ≤ n) :
    invLam3Sq (n + 1) * (2 * n - 1) = 16 * (n * n) * (2 * n + 1) * invLam3Sq n := by
  unfold invLam3Sq
  have h1 : 2 * (n + 1) - 2 = (2 * n - 2) + 2 := by omega
  have h2 : 2 * (n + 1) - 1 = 2 * n + 1 := by omega
  have h3 : n + 1 - 1 = n := by omega
  have h4 : fact n = n * fact (n - 1) := by
    cases n with
    | zero => omega
    | succ k => simp [fact]
  rw [h1, h2, h3, h4, Nat.pow_add]
  have h42 : (4 : Nat) ^ 2 = 16 := rfl
  rw [h42]
  ac_rfl
