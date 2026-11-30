-- Prove2me | solution 1 for O3.belowFinalScalarBudget
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:56:43.194378+00:00
-- url     : https://prove2.me/submissions/66d3814e-fabd-47a0-b0af-4920756037e7

import Definitions.hex_4e.hex_a8.Def_O3_Foundation
import Definitions.hex_06.hex_23.Def_O3_BelowTwo

set_option autoImplicit true
open O3
namespace O3
theorem _root_.solution {sigma eps D : ℝ}
    (hsigma : 0 < sigma) (hsigma1 : sigma < 1)
    (heps : 0 < eps) (hD : 0 < D) :
    belowLambda eps D * D + belowRho sigma eps +
        belowRho sigma eps / sigma < eps := by
  have hsigma_ne : sigma ≠ 0 := ne_of_gt hsigma
  have hD_ne : D ≠ 0 := ne_of_gt hD
  rw [belowLambda, belowRho]
  field_simp [hsigma_ne, hD_ne]
  nlinarith
end O3
