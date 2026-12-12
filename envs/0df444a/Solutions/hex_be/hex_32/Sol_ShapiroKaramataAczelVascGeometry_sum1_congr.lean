-- Prove2me | solution 1 for ShapiroKaramataAczelVascGeometry.sum1_congr
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-12T15:13:02.881426+00:00
-- url     : https://prove2.me/submissions/929bb27e-b2ee-4972-9db0-5067e68aaac0

import Definitions.hex_10.hex_59.Def_ShapiroKaramataAczelVascGeometry_9QFTM1

open ShapiroKaramataAczelVascGeometry
theorem solution {f g : Nat → Int} :
    ∀ n : Nat, (∀ k, 1 ≤ k → k ≤ n → f k = g k) → sum1 f n = sum1 g n := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro h
    simp only [sum1]
    rw [ih (fun k h1 h2 => h k h1 (by omega)), h (n + 1) (by omega) (Nat.le_refl _)]
