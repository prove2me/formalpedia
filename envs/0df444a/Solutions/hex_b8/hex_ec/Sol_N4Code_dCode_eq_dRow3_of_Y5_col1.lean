-- Prove2me | solution 1 for N4Code.dCode_eq_dRow3_of_Y5_col1
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:01:41.495162+00:00
-- url     : https://prove2.me/submissions/99229e8f-440e-4fa7-9356-1a78ab4c48f0

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Theorems.hex_50.hex_af.Thm_N4Code_Y5_iff_col1
import Theorems.hex_49.hex_a9.Thm_N4Code_dCode_eq_min_dO_dP


set_option autoImplicit true
open N4Code
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n : ℕ} (C : Code n) (t : Fin n) (y : Word n)
    (hcol : C t = col1) (hy : Y5 C t y) : dCode C y = dRow C 3 y := by
  have h := (Y5_iff_col1 C t y hcol).1 hy
  rcases h with ⟨_hyt, hmin, hd2⟩
  rw [dCode_eq_min_dO_dP C y]
  have hdO : dO C y = dRow C 3 y := by
    change min (dRow C 0 y) (min (dRow C 1 y) (dRow C 3 y)) = dRow C 3 y
    have hd0 : dRow C 3 y ≤ dRow C 0 y := by
      have h0 : dRow C 3 y + 2 ≤ dRow C 0 y := (le_min_iff.mp hmin).1
      omega
    have hd1 : dRow C 3 y ≤ dRow C 1 y := by
      have h1 : dRow C 3 y + 2 ≤ dRow C 1 y := (le_min_iff.mp hmin).2
      omega
    rw [min_eq_right hd1, min_eq_right hd0]
  have hdP : dP C y = dRow C 3 y + 1 := by
    change dRow C 2 y = dRow C 3 y + 1
    exact hd2
  rw [hdO, hdP]
  exact min_eq_left (Nat.le_succ _)
end N4Code
