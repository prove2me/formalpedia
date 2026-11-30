-- Prove2me | solution 1 for N4Code.palomar_thm2_residue0
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:13:32.509373+00:00
-- url     : https://prove2.me/submissions/b735c486-5528-4117-8a1c-f685e1891924

import Definitions.hex_f5.hex_42.Def_N4Code
import Definitions.hex_3c.hex_af.Def_N4Code_Solution
import Theorems.hex_07.hex_49.Thm_N4Code_linear_opt_residue0


set_option autoImplicit true

namespace N4Code
theorem _root_.solution {k : ℕ} (hk : k ≥ 2) :
    (∀ D : N4Code.Code (k + 1 + k + (k - 1)), N4Code.IsLinear D →
        ¬ N4Code.Equivalent (N4Code.linCode (k + 1) (k + 1) (k - 2) (by omega)) D →
        ¬ N4Code.Equivalent (N4Code.linCode (k + 1) k (k - 1) (by omega)) D →
          N4Code.UniversalStrictBetter
            (N4Code.linCode (k + 1) (k + 1) (k - 2) (by omega)) D) ∧
      (∀ D : N4Code.Code (k + 1 + k + (k - 1)), N4Code.IsLinear D →
        ¬ N4Code.Equivalent (N4Code.linCode (k + 1) (k + 1) (k - 2) (by omega)) D →
        ¬ N4Code.Equivalent (N4Code.linCode (k + 1) k (k - 1) (by omega)) D →
          N4Code.UniversalStrictBetter
            (N4Code.linCode (k + 1) k (k - 1) (by omega)) D) := by
  exact N4Code.linear_opt_residue0 hk
end N4Code
