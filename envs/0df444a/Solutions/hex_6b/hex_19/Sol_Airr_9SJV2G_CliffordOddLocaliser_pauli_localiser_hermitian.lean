-- Prove2me | solution 1 for Airr_9SJV2G.CliffordOddLocaliser.pauli_localiser_hermitian
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T09:37:24.275363+00:00
-- url     : https://prove2.me/submissions/7f81d300-74ca-413e-be94-ed1d651c4943

import Definitions.hex_08.hex_39.Def_CliffordOddLocaliser_9SJV2G

open Airr_9SJV2G.CliffordOddLocaliser Airr_9SJV2G.CliffordOddLocaliser.GInt Airr_9SJV2G CliffordOddLocaliser GInt

theorem solution :
    ∀ r c : Fin 4, pauliL0 c r = GInt.conj (pauliL0 r c) := by
  decide
