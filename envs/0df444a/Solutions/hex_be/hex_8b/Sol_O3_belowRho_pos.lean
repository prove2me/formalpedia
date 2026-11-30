-- Prove2me | solution 1 for O3.belowRho_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:55:04.03656+00:00
-- url     : https://prove2.me/submissions/55ad7bcb-a8fe-4591-a3c6-550ee39267d8

import Definitions.hex_4e.hex_a8.Def_O3_Foundation
import Definitions.hex_06.hex_23.Def_O3_BelowTwo

set_option autoImplicit true
open O3
namespace O3
theorem _root_.solution {sigma eps : ℝ} (hsigma : 0 < sigma) (heps : 0 < eps) :
    0 < belowRho sigma eps := by
  exact div_pos (mul_pos hsigma heps) (by norm_num)
end O3
