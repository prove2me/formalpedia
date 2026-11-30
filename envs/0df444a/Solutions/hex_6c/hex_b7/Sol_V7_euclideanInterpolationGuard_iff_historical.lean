-- Prove2me | solution 1 for V7.euclideanInterpolationGuard_iff_historical
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T00:08:21.771426+00:00
-- url     : https://prove2.me/submissions/8df7bd22-c711-459a-a2aa-2a8525ce8ee1

import Definitions.hex_42.hex_c2.Def_V7_Proofs_Shared
import Definitions.hex_14.hex_8d.Def_O3_Stage3Descent
import Definitions.hex_47.hex_89.Def_V7_Proofs_GuardAdapters

set_option autoImplicit true
open V7
namespace V7
theorem _root_.solution (M : ℝ)
    (oracle : PairOracle d) (x y : Point d) :
    EuclideanInterpolationGuard M oracle x y ↔
      (O3.interpolationGuard (oracle.value x) (oracle.value y)
        (pairing (oracle.gradient y) (x - y))
        ((lpNorm 2 (oracle.gradient x - oracle.gradient y)) ^ (2 : ℕ)) M).Holds := by
  rfl
end V7
