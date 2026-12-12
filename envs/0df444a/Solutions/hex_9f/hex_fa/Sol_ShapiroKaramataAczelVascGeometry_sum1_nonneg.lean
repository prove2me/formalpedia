-- Prove2me | solution 1 for ShapiroKaramataAczelVascGeometry.sum1_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-12T15:12:56.424376+00:00
-- url     : https://prove2.me/submissions/6b2a44ca-8161-4afa-9160-1bfa6cb4b535

import Definitions.hex_10.hex_59.Def_ShapiroKaramataAczelVascGeometry_9QFTM1

open ShapiroKaramataAczelVascGeometry
theorem solution {f : Nat → Int} :
    ∀ n : Nat, (∀ k, 1 ≤ k → k ≤ n → 0 ≤ f k) → 0 ≤ sum1 f n := by
  intro n
  induction n with
  | zero => intro _; simp [sum1]
  | succ n ih =>
    intro h
    simp only [sum1]
    have := ih (fun k h1 h2 => h k h1 (by omega))
    have := h (n + 1) (by omega) (Nat.le_refl _)
    omega
