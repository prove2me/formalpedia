-- Prove2me | solution 1 for N4Code.palomar_thm1
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T07:43:15.117651+00:00
-- url     : https://prove2.me/submissions/e11368c0-c4c8-47cb-81ad-62d734a0b177

import Definitions.hex_f5.hex_42.Def_N4Code
import Definitions.hex_3c.hex_af.Def_N4Code_Solution
import Theorems.hex_8d.hex_c0.Thm_N4Code_optimal_in_linear_or_class1


set_option autoImplicit true

namespace N4Code
theorem _root_.solution (n : ℕ) (hn : 2 ≤ n) :
    ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
      ∃ C : N4Code.Code n, (N4Code.IsLinear C ∨ N4Code.ClassI C) ∧ N4Code.OptimalAt C ε := by
  exact N4Code.optimal_in_linear_or_class1 n hn
end N4Code
