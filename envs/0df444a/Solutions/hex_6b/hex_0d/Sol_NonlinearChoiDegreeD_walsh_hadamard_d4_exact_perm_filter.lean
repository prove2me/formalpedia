-- Prove2me | solution 1 for NonlinearChoiDegreeD.walsh_hadamard_d4_exact_perm_filter
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T14:15:49.053845+00:00
-- url     : https://prove2.me/submissions/8c77e2ba-98ae-4a43-9805-ac442137b6ce

import Definitions.hex_64.hex_cb.Def_NonlinearChoiDegreeD_88JV9H

open NonlinearChoiDegreeD

theorem solution :
    ∀ a b c e : Fin 4,
      whWeight 4 [a.val, b.val, c.val, e.val] =
        if isPerm 4 [a.val, b.val, c.val, e.val] then 8 else 0 := by
  decide
