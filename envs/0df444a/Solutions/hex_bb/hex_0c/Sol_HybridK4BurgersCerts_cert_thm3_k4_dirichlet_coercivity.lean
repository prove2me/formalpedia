-- Prove2me | solution 1 for HybridK4BurgersCerts.cert_thm3_k4_dirichlet_coercivity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T22:31:02.890862+00:00
-- url     : https://prove2.me/submissions/c8895b8b-0d9f-4c41-934b-0fde5e47ada9

import Definitions.hex_5f.hex_f2.Def_HybridK4BurgersCerts_8GDBJH

open HybridK4BurgersCerts

theorem solution :
    -- 2 - sqrt(2) > 585/1000 <=> sqrt(2) < 1415/1000 <=> 2*10^6 < 1415^2 (2000000 < 2002225)
    -- 2 - sqrt(2) < 586/1000 <=> sqrt(2) > 1414/1000 <=> 1414^2 < 2*10^6 (1999396 < 2000000)
    -- Matrix trace = 2+2+2 = 6; sum of 2x2 principal minors = (4-0)+(4-1)+(4-1) = 10; det = 2*(4-1) - 1*(2) = 4
    (2 + 2 + 2 == 6)
    && (4 + 3 + 3 == 10)
    && (2 * 3 == 4 + 2)
    && Nat.blt 2000000 (1415 * 1415)
    && Nat.blt (1414 * 1414) 2000000 = true := by
  rfl
