-- Prove2me | solution 1 for N4Code.dCode_flip35
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:37:22.245448+00:00
-- url     : https://prove2.me/submissions/627fb8ae-c516-4407-bf7d-696d0d14bcf1

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Theorems.hex_96.hex_77.Thm_N4Code_lin_dCode_eq_min
import Theorems.hex_f0.hex_b1.Thm_N4Code_linO_flip35
import Theorems.hex_bc.hex_ac.Thm_N4Code_linP_flip35

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n3 n5 n6 : ℕ} (y : Word (n3 + n5 + n6)) :
    dCode (linearCode n3 n5 n6) (flip35 y) = dCode (linearCode n3 n5 n6) y := by
  rw [lin_dCode_eq_min, linO_flip35, linP_flip35]
  rw [← lin_dCode_eq_min]
end N4Code
