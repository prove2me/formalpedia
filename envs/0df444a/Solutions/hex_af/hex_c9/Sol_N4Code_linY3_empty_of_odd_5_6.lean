-- Prove2me | solution 1 for N4Code.linY3_empty_of_odd_5_6
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:39:25.549897+00:00
-- url     : https://prove2.me/submissions/ebb39e28-7dc6-4f4f-8f6c-aba735e2837d

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Theorems.hex_f7.hex_d4.Thm_N4Code_linY3_implies_same_parity_5_6

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n3 n5 n6 : ℕ} (h : Odd (n5 + n6))
    (y : Word (n3 + n5 + n6)) (t : Fin (n3 + n5 + n6))
    (hcol : linearCode n3 n5 n6 t = col3) :
    ¬ linY3 (linearCode n3 n5 n6) t y := by
  intro hy
  have hpar := linY3_implies_same_parity_5_6 y t hcol hy
  have hpar' : Even (n5 + n6) := Nat.even_add.mpr hpar
  rcases hpar' with ⟨r, hr⟩
  rcases h with ⟨k, hk⟩
  omega
end N4Code
