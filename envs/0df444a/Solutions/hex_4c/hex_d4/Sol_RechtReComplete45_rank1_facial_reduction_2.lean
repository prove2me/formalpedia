-- Prove2me | solution 2 for RechtReComplete45.rank1_facial_reduction
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T23:31:19.204543+00:00
-- url     : https://prove2.me/submissions/688e1bf2-fc39-4752-87b4-9de767f197e0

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
  rw [h_decomp]
  have h_add_r : ∀ x y z, Q x (add y z) = Q x y + Q x z := by
    intro x y z; rw [h_sym, h_add_l, h_sym y x, h_sym z x]
  have h_smul_r : ∀ a x y, Q x (smul a y) = a * Q x y := by
    intro a x y; rw [h_sym, h_smul_l, h_sym y x]
  rw [h_add_l, h_add_r, h_add_r, h_smul_l, h_smul_r, h_smul_l, h_smul_r]
  rw [h_ker u, h_ker w, h_sym u w, h_ker u]
  omega
