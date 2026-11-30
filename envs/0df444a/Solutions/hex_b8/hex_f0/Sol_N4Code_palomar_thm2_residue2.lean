-- Prove2me | solution 1 for N4Code.palomar_thm2_residue2
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:13:31.635884+00:00
-- url     : https://prove2.me/submissions/b893345d-6153-413d-ba0d-61a3f6485a76

import Definitions.hex_f5.hex_42.Def_N4Code
import Definitions.hex_3c.hex_af.Def_N4Code_Solution
import Theorems.hex_e3.hex_2e.Thm_N4Code_linear_opt_residue2


set_option autoImplicit true

namespace N4Code
theorem _root_.solution {k : ℕ} (hk : k ≥ 1) :
    ∀ D : N4Code.Code (k + k + (k - 1)), N4Code.IsLinear D →
      ¬ N4Code.Equivalent (N4Code.linearCode k k (k - 1)) D →
        N4Code.UniversalStrictBetter (N4Code.linearCode k k (k - 1)) D := by
  exact N4Code.linear_opt_residue2 hk
end N4Code
