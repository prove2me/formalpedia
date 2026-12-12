-- Prove2me | solution 1 for C89cBilinearRefinement.bernstein7_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T05:33:53.991828+00:00
-- url     : https://prove2.me/submissions/3976ca30-6b96-4062-94ce-f4af8dcb9dc9

import Definitions.hex_96.hex_f9.Def_C89cBilinearRefinement_9YM9BG

open C89cBilinearRefinement

theorem solution (r d : Int) (hr : 0 ≤ r) (hrd : r ≤ d)
    (b0 b1 b2 b3 b4 b5 b6 b7 : Int)
    (h0 : 0 ≤ b0) (h1 : 0 ≤ b1) (h2 : 0 ≤ b2) (h3 : 0 ≤ b3)
    (h4 : 0 ≤ b4) (h5 : 0 ≤ b5) (h6 : 0 ≤ b6) (h7 : 0 ≤ b7) :
    let u := d - r
    0 ≤ b0 * u ^ 7 + b1 * r * u ^ 6 + b2 * r ^ 2 * u ^ 5 + b3 * r ^ 3 * u ^ 4 +
        b4 * r ^ 4 * u ^ 3 + b5 * r ^ 5 * u ^ 2 + b6 * r ^ 6 * u + b7 * r ^ 7 := by
  intro u
  have hu : 0 ≤ u := Int.sub_nonneg.mpr hrd
  have hp_r : ∀ k : Nat, 0 ≤ r ^ k := fun k => by
    induction k with
    | zero => simp
    | succ k ih => rw [Int.pow_succ]; exact Int.mul_nonneg ih hr
  have hp_u : ∀ k : Nat, 0 ≤ u ^ k := fun k => by
    induction k with
    | zero => simp
    | succ k ih => rw [Int.pow_succ]; exact Int.mul_nonneg ih hu
  have t0 : 0 ≤ b0 * u ^ 7 := Int.mul_nonneg h0 (hp_u 7)
  have t1 : 0 ≤ b1 * r * u ^ 6 := Int.mul_nonneg (Int.mul_nonneg h1 hr) (hp_u 6)
  have t2 : 0 ≤ b2 * r ^ 2 * u ^ 5 := Int.mul_nonneg (Int.mul_nonneg h2 (hp_r 2)) (hp_u 5)
  have t3 : 0 ≤ b3 * r ^ 3 * u ^ 4 := Int.mul_nonneg (Int.mul_nonneg h3 (hp_r 3)) (hp_u 4)
  have t4 : 0 ≤ b4 * r ^ 4 * u ^ 3 := Int.mul_nonneg (Int.mul_nonneg h4 (hp_r 4)) (hp_u 3)
  have t5 : 0 ≤ b5 * r ^ 5 * u ^ 2 := Int.mul_nonneg (Int.mul_nonneg h5 (hp_r 5)) (hp_u 2)
  have t6 : 0 ≤ b6 * r ^ 6 * u := Int.mul_nonneg (Int.mul_nonneg h6 (hp_r 6)) hu
  have t7 : 0 ≤ b7 * r ^ 7 := Int.mul_nonneg h7 (hp_r 7)
  omega
