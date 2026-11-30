-- Prove2me | solution 1 for N4Code.palomar_thm4
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T10:50:10.573876+00:00
-- url     : https://prove2.me/submissions/87856cd1-e037-49e3-8d07-06b91af0c31a

import Definitions.hex_f5.hex_42.Def_N4Code
import Definitions.hex_3c.hex_af.Def_N4Code_Solution
import Theorems.hex_a6.hex_97.Thm_N4Code_universal_strict_better_of_not_linear


set_option autoImplicit true

namespace N4Code
theorem _root_.solution (n : ℕ) (hn : n > 3)
    (hcond : ∀ C : N4Code.Code n, N4Code.ClassI C → N4Code.count C 1 ≥ 3 →
      ∀ t : Fin n, C t = N4Code.col1 →
        N4Code.UniversalBetter (N4Code.replaceColumn C t (N4Code.argminType C)) C) :
    ∀ C : N4Code.Code n,
      (∀ C' : N4Code.Code n, N4Code.Equivalent C C' → ¬ N4Code.IsLinear C') →
        ∃ D : N4Code.Code n, N4Code.UniversalStrictBetter D C := by
  exact N4Code.universal_strict_better_of_not_linear n hn hcond
end N4Code
