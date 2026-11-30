-- Prove2me | solution 1 for N4Code.n_plus1_div3_of_mod2
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T01:58:15.325465+00:00
-- url     : https://prove2.me/submissions/3a0c67f4-99d6-4c20-b33e-eb03ff85e318

import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Definitions.hex_f1.hex_cc.Def_N4Code_Nbig

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n : ℕ} (h : n % 3 = 2) : (n + 1) / 3 = n / 3 + 1 := by
  have hn : n = 3 * (n / 3) + 2 := by rw [← Nat.mod_add_div n 3]; omega
  have h1 : n + 1 = 3 * (n / 3 + 1) := by omega
  rw [h1, Nat.mul_comm, Nat.mul_div_left (n / 3 + 1) (by decide : 0 < 3)]
end N4Code
