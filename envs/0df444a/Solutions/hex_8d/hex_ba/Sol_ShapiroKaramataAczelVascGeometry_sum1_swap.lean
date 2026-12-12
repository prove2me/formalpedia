-- Prove2me | solution 1 for ShapiroKaramataAczelVascGeometry.sum1_swap
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-12T15:13:06.91032+00:00
-- url     : https://prove2.me/submissions/4322b98e-e592-493a-8d7e-ef18b1f0ccd1

import Definitions.hex_10.hex_59.Def_ShapiroKaramataAczelVascGeometry_9QFTM1

open ShapiroKaramataAczelVascGeometry
theorem solution (F : Nat → Nat → Int) :
    ∀ m n : Nat, sum1 (fun i => sum1 (fun j => F i j) n) m = sum1 (fun j => sum1 (fun i => F i j) m) n := by
  have hadd : ∀ (f g : Nat → Int) (n : Nat), sum1 (fun i => f i + g i) n = sum1 f n + sum1 g n := by
    intro f g n
    induction n with
    | zero => simp [sum1]
    | succ n ih => simp only [sum1, ih]; omega
  have hz : ∀ n, sum1 (fun _ => 0) n = 0 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => simp only [sum1, ih]; rfl
  intro m n
  induction m with
  | zero => simp only [sum1]; exact (hz n).symm
  | succ m ih =>
    simp only [sum1]
    rw [ih, hadd]
