-- Prove2me | solution 1 for LgtRecoverabilityWilsonV2.cert_ladder_4x1_exact_incidence
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T06:56:45.636934+00:00
-- url     : https://prove2.me/submissions/f7aa6e38-a2d3-4dad-809a-4b40a39fa4fe

import Definitions.hex_7e.hex_09.Def_LgtRecoverabilityWilsonV2_8DTTKP

open LgtRecoverabilityWilsonV2
theorem solution :
    (∀ v : Fin 10, ∀ p : Fin 4,
      parityBits 13 (ladder4x1StarMask v.val &&& ladder4x1PlaqMask p.val) = 0) ∧
    ((List.finRange 10).foldl (fun acc v => acc ^^^ ladder4x1StarMask v.val) 0 = 0) := by
  decide
