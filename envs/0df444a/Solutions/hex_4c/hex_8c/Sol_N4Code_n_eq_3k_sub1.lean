-- Prove2me | solution 1 for N4Code.n_eq_3k_sub1
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T01:58:05.542354+00:00
-- url     : https://prove2.me/submissions/4eae26ea-b92b-4a09-93e6-257a1a13bd15

import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Definitions.hex_f1.hex_cc.Def_N4Code_Nbig

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n : ℕ} (h : n % 3 = 2) :
    n = ((n + 1) / 3) + ((n + 1) / 3) + (((n + 1) / 3) - 1) := by
  have hn : n = 3 * (n / 3) + 2 := by
    rw [← Nat.mod_add_div n 3]
    omega
  have hk : (n + 1) / 3 = n / 3 + 1 := by
    have h1 : n + 1 = 3 * (n / 3 + 1) := by omega
    rw [h1, Nat.mul_comm, Nat.mul_div_left (n / 3 + 1) (by decide : 0 < 3)]
  omega
end N4Code
