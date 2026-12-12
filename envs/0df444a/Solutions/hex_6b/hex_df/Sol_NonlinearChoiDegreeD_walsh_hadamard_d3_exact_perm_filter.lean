-- Prove2me | solution 1 for NonlinearChoiDegreeD.walsh_hadamard_d3_exact_perm_filter
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T14:15:37.628449+00:00
-- url     : https://prove2.me/submissions/cb3a914c-d3a8-491d-9701-16b459b226f4

import Definitions.hex_64.hex_cb.Def_NonlinearChoiDegreeD_88JV9H

open NonlinearChoiDegreeD

theorem solution :
    ∀ a b c : Fin 3,
      whWeight 3 [a.val, b.val, c.val] = if isPerm 3 [a.val, b.val, c.val] then 4 else 0 := by
  decide
