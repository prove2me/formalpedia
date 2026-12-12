-- Prove2me | solution 1 for Airr_9SJV2G.CliffordOddLocaliser.odd_localiser_pythagorean_n3_exact
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T09:39:15.149512+00:00
-- url     : https://prove2.me/submissions/9a11113a-221e-4029-ace8-56571f4b3ef6

import Definitions.hex_08.hex_39.Def_CliffordOddLocaliser_9SJV2G

open Airr_9SJV2G.CliffordOddLocaliser Airr_9SJV2G.CliffordOddLocaliser.GInt Airr_9SJV2G CliffordOddLocaliser GInt

theorem solution :
    (∀ r c : Fin 6, pyth6M r c = pyth6M c r) ∧
    (∀ r c : Fin 6,
      mat6MulI (mat6MulI (mat6ShiftI pyth6M (-5)) (mat6ShiftI pyth6M (-1)))
        (mat6ShiftI pyth6M 4) r c = 0) ∧
    mat6TrI pyth6M = 0 ∧
    mat6TrI (mat6MulI pyth6M pyth6M) = 60 ∧
    mat6TrI (mat6MulI (mat6MulI pyth6M pyth6M) pyth6M) = 0 ∧
    mat6TrI (mat6MulI (mat6MulI pyth6M pyth6M) (mat6MulI pyth6M pyth6M)) = 1140 := by
  decide
