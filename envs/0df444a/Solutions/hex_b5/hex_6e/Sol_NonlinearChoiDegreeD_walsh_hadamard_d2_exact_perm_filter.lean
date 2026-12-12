-- Prove2me | solution 1 for NonlinearChoiDegreeD.walsh_hadamard_d2_exact_perm_filter
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T14:15:25.394156+00:00
-- url     : https://prove2.me/submissions/355aa429-73d3-4e56-9ec1-8278ef6e350a

import Definitions.hex_64.hex_cb.Def_NonlinearChoiDegreeD_88JV9H

open NonlinearChoiDegreeD

theorem solution :
    ∀ a b : Fin 2,
      whWeight 2 [a.val, b.val] = if isPerm 2 [a.val, b.val] then 2 else 0 := by
  decide
