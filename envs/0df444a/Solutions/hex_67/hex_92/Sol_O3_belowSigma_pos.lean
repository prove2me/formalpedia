-- Prove2me | solution 1 for O3.belowSigma_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:54:58.025716+00:00
-- url     : https://prove2.me/submissions/3b6d5dfc-5d26-42d8-bded-239d8d66f38c

import Definitions.hex_4e.hex_a8.Def_O3_Foundation
import Definitions.hex_06.hex_23.Def_O3_BelowTwo

set_option autoImplicit true
open O3
namespace O3
theorem _root_.solution {p : ℝ} (hp : BelowTwoRegime p) :
    0 < belowSigma p := by
  exact sub_pos.mpr hp.1
end O3
