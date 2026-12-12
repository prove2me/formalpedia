-- Prove2me | solution 1 for QuadraturePeanoGrussEuler.sum1_le
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T17:19:58.470501+00:00
-- url     : https://prove2.me/submissions/5378b020-5979-40b1-8b36-3595eacdf4b3

import Definitions.hex_68.hex_b1.Def_QuadraturePeanoGrussEuler_9Z99G8

open QuadraturePeanoGrussEuler

theorem solution {f g : Nat → Int} :
    ∀ n : Nat, (∀ k, 1 ≤ k → k ≤ n → f k ≤ g k) → sum1 f n ≤ sum1 g n
  | 0, _ => by simp [sum1]
  | n + 1, h => by
    simp only [sum1]
    have h1 := solution n (fun k hk1 hkn => h k hk1 (by omega))
    have h2 := h (n + 1) (by omega) (by omega)
    omega
