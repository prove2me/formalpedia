-- Prove2me | solution 1 for N4Code.linY5_flip35
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:39:29.603129+00:00
-- url     : https://prove2.me/submissions/769e8aee-8c59-4e00-9be1-c3928e58e0a9

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Theorems.hex_f0.hex_b1.Thm_N4Code_linO_flip35
import Theorems.hex_bc.hex_ac.Thm_N4Code_linP_flip35
import Theorems.hex_3d.hex_6c.Thm_N4Code_flipBit_comm_flip35

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n3 n5 n6 : ℕ} (y : Word (n3 + n5 + n6))
    (t : Fin (n3 + n5 + n6)) (ht : t.val < n3 + n5) :
    linY5 (linearCode n3 n5 n6) t (flip35 y) ↔ linY5 (linearCode n3 n5 n6) t y := by
  unfold linY5 gY5
  simp [flipBit_comm_flip35 t ht y, linO_flip35, linP_flip35]
end N4Code
