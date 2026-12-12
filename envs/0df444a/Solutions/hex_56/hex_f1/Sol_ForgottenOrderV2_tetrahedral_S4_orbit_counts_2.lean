-- Prove2me | solution 2 for ForgottenOrderV2.tetrahedral_S4_orbit_counts
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T02:33:52.30171+00:00
-- url     : https://prove2.me/submissions/6683e5fa-65dc-403e-a985-4fe4f8f27f1b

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
