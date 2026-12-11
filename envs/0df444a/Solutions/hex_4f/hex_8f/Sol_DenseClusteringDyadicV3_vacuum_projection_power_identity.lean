-- Prove2me | solution 1 for DenseClusteringDyadicV3.vacuum_projection_power_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T04:47:36.262994+00:00
-- url     : https://prove2.me/submissions/0f223241-1904-4898-8df0-1a95b7626276

import Definitions.hex_b2.hex_f4.Def_DenseClusteringDyadicV3_8JPSDE

open DenseClusteringDyadicV3 DenseClusteringDyadicV3.Mat2

theorem solution
    {α : Type} (mul sub : α → α → α)
    (T P : α)
    (h_dist_r : ∀ x y z, mul (sub x y) z = sub (mul x z) (mul y z))
    (h_dist_l : ∀ x y z, mul x (sub y z) = sub (mul x y) (mul x z))
    (h_sub_sub : ∀ x y z, sub (sub x y) (sub z z) = sub x y)
    (h_assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z))
    (hTP : mul T P = P) (hPT : mul P T = P) (hPP : mul P P = P) :
    let pow : α → Nat → α := fun A n => Nat.rec A (fun _ acc => mul acc A) n
    ∀ n : Nat, pow (sub T P) n = sub (pow T n) P := by
  intro pow n
  induction n with
  | zero => rfl
  | succ k ih =>
    change mul (pow (sub T P) k) (sub T P) = sub (mul (pow T k) T) P
    rw [ih, h_dist_r, h_dist_l, h_dist_l, hPT, hPP]
    have hpowTP : ∀ m : Nat, mul (pow T m) P = P := by
      intro m
      induction m with
      | zero => exact hTP
      | succ j ihj =>
        change mul (mul (pow T j) T) P = P
        rw [h_assoc, hTP, ihj]
    rw [hpowTP k]
    exact h_sub_sub (mul (pow T k) T) P P
