-- Prove2me | solution 1 for N4Code.n_eq_3k_add1
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T01:58:10.188786+00:00
-- url     : https://prove2.me/submissions/ec99b0ce-0b49-4d71-a51b-02866de55111

import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Definitions.hex_f1.hex_cc.Def_N4Code_Nbig

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n : ℕ} (h : n % 3 = 1) (_hn1 : 1 ≤ n) :
    n = (n - 1) / 3 + 1 + (n - 1) / 3 + (n - 1) / 3 := by
  have hn : n = 3 * (n / 3) + 1 := by
    rw [← Nat.mod_add_div n 3]
    omega
  have hk : (n - 1) / 3 = n / 3 := by
    have h1 : n - 1 = 3 * (n / 3) := by omega
    rw [h1, Nat.mul_comm, Nat.mul_div_left (n / 3) (by decide : 0 < 3)]
  omega
end N4Code
