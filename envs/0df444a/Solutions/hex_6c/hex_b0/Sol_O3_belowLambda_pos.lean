-- Prove2me | solution 1 for O3.belowLambda_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:55:00.74069+00:00
-- url     : https://prove2.me/submissions/33802cd9-7d66-4c2c-b4a6-9f130644cf5f

import Definitions.hex_4e.hex_a8.Def_O3_Foundation
import Definitions.hex_06.hex_23.Def_O3_BelowTwo

set_option autoImplicit true
open O3
namespace O3
theorem _root_.solution {eps D : ℝ} (heps : 0 < eps) (hD : 0 < D) :
    0 < belowLambda eps D := by
  exact div_pos heps (mul_pos (by norm_num) hD)
end O3
