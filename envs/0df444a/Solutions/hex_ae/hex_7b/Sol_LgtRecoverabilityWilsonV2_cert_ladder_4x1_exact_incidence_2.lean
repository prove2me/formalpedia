-- Prove2me | solution 2 for LgtRecoverabilityWilsonV2.cert_ladder_4x1_exact_incidence
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T07:02:12.449913+00:00
-- url     : https://prove2.me/submissions/69480ff9-1b90-46ca-a91d-4e42f7df2143

import Definitions.hex_7e.hex_09.Def_LgtRecoverabilityWilsonV2_8DTTKP

open LgtRecoverabilityWilsonV2

theorem solution :
    (∀ v : Fin 10, ∀ p : Fin 4,
      parityBits 13 (ladder4x1StarMask v.val &&& ladder4x1PlaqMask p.val) = 0) ∧
    ((List.finRange 10).foldl (fun acc v => acc ^^^ ladder4x1StarMask v.val) 0 = 0) := by
  decide
