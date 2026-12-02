-- Prove2me | solution 1 for SquareMaximality.nat_ne_of_log_lt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:59:41.951624+00:00
-- url     : https://prove2.me/submissions/20a579ad-f8b9-423e-8633-bf071a510af9

import Mathlib
import Definitions.hex_88.hex_3c.Def_SquareMaximality_Logic
import Theorems.hex_04.hex_f2.Thm_SquareMaximality_nat_lt_of_log_lt

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
namespace SquareMaximality
theorem _root_.solution {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hlog : Real.log (m : ℝ) < Real.log (n : ℝ)) :
    m ≠ n :=
  ne_of_lt (nat_lt_of_log_lt hm hn hlog)
end SquareMaximality
