-- Prove2me | solution 1 for ForgottenOrderV2.tetrahedral_S4_orbit_counts
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T02:31:57.045039+00:00
-- url     : https://prove2.me/submissions/3a8b7089-3176-45ed-9b0f-edd47bb67e42

import Definitions.hex_fe.hex_76.Def_ForgottenOrderV2_9T4RBD

open ForgottenOrderV2

theorem solution :
    let hs := allPerms4.map holonomyBloch
    allPerms4.length = 24 ∧
    allPerms4.Nodup ∧
    countVec ⟨4, 0, 0⟩ hs = 4 ∧
    countVec ⟨-4, 0, 0⟩ hs = 4 ∧
    countVec ⟨0, 4, 0⟩ hs = 4 ∧
    countVec ⟨0, -4, 0⟩ hs = 4 ∧
    countVec ⟨0, 0, 4⟩ hs = 4 ∧
    countVec ⟨0, 0, -4⟩ hs = 4 := by
  decide