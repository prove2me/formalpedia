-- Prove2me | solution 1 for RechtReComplete45.rank1_facial_reduction
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-10T20:59:46.863657+00:00
-- url     : https://prove2.me/submissions/9bcc1e46-78cf-4cf1-b8de-0cfa9df03185

import Definitions.hex_c9.hex_52.Def_RechtReComplete45_9EP97Z

open RechtReComplete45
theorem solution
    {V : Type} (Q : V → V → Int)
    (add : V → V → V) (smul : Int → V → V)
    (h_sym : ∀ x y, Q x y = Q y x)
    (h_add_l : ∀ x y z, Q (add x y) z = Q x z + Q y z)
    (h_smul_l : ∀ c x y, Q (smul c x) y = c * Q x y)
    (w : V) (h_ker : ∀ y, Q w y = 0)
    (v u : V) (c : Int) (h_decomp : v = add u (smul c w)) :
    Q v v = Q u u := by
  subst h_decomp
  rw [h_add_l, h_smul_l, h_ker, h_sym u, h_add_l, h_smul_l, h_ker]
  simp
