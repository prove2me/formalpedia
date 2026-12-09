-- Prove2me | solution 1 for Cycbp.closed_path_adj_mod
-- status  : ACCEPTED   (prove)
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T06:37:07.234966+00:00
-- url     : https://prove2.me/submissions/97fed4f7-d978-455e-a441-7fd42f3b096f

import Definitions.hex_07.hex_0e.Def_Cycbp_PathFn
import Theorems.hex_d1.hex_28.Thm_Cycbp_closed_path_adj_mod_aux

open Cycbp
universe u

theorem solution {V : Type u} {G : SimpleGraph V} {k m : ℕ} (hk : 4 ≤ k)
    (hcl : ∀ x y, x ≠ y → HasKPath G k x y → G.Adj x y) {f : ℕ → V} {x y : V}
    (hf : IsPathFn G (m + 1) f x y) (hm : m % (k - 2) = 1) : G.Adj x y :=
  closed_path_adj_mod_aux hk hcl m f x y hf hm
