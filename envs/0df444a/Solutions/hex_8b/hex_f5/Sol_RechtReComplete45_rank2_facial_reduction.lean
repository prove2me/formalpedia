-- Prove2me | solution 1 for RechtReComplete45.rank2_facial_reduction
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-10T21:02:34.532926+00:00
-- url     : https://prove2.me/submissions/8e79dc92-b893-4931-ab85-a1aeb4a89c7d

import Definitions.hex_c9.hex_52.Def_RechtReComplete45_9EP97Z

open RechtReComplete45
theorem solution
    {V : Type} (Q : V → V → Int)
    (add : V → V → V) (smul : Int → V → V)
    (h_sym : ∀ x y, Q x y = Q y x)
    (h_add_l : ∀ x y z, Q (add x y) z = Q x z + Q y z)
    (h_smul_l : ∀ c x y, Q (smul c x) y = c * Q x y)
    (w1 w2 : V) (h_ker1 : ∀ y, Q w1 y = 0) (h_ker2 : ∀ y, Q w2 y = 0)
    (v u : V) (c1 c2 : Int) (h_decomp : v = add (add u (smul c1 w1)) (smul c2 w2)) :
    Q v v = Q u u := by
  subst h_decomp
  simp only [h_add_l, h_smul_l, h_ker1, h_ker2, Int.mul_zero, Int.add_zero]
  rw [h_sym u]
  simp only [h_add_l, h_smul_l, h_ker1, h_ker2, Int.mul_zero, Int.add_zero]
