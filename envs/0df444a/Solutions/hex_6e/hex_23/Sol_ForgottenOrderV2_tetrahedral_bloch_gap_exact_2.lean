-- Prove2me | solution 2 for ForgottenOrderV2.tetrahedral_bloch_gap_exact
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T02:34:25.516639+00:00
-- url     : https://prove2.me/submissions/25efae95-dd9a-49cd-8a9b-820c363d0602

import Definitions.hex_fe.hex_76.Def_ForgottenOrderV2_9T4RBD

open ForgottenOrderV2

theorem solution :
    let M : Fin 3 → Fin 3 → Int := fun r c => if r = c then 4 else 0
    let trCof := cofEntry M 0 0 + cofEntry M 1 1 + cofEntry M 2 2
    ∀ r c : Fin 3,
      2 * ((if r = c then trCof else 0) - cofEntry M r c) = (if r = c then 64 else 0) := by
  decide
