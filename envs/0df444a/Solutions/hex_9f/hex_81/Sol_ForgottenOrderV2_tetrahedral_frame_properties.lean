-- Prove2me | solution 1 for ForgottenOrderV2.tetrahedral_frame_properties
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T02:31:56.157912+00:00
-- url     : https://prove2.me/submissions/3cb97ebe-e73b-4c58-86b6-c72e5f41db51

import Definitions.hex_fe.hex_76.Def_ForgottenOrderV2_9T4RBD

open ForgottenOrderV2

theorem solution :
    addVec (addVec (tetVec 0) (tetVec 1)) (addVec (tetVec 2) (tetVec 3)) = ⟨0, 0, 0⟩ ∧
    dot (tetVec 0) (tetVec 0) = 3 ∧
    dot (tetVec 0) (tetVec 1) = -1 ∧
    (∀ r c : Fin 3,
      outerEntry (tetVec 0) (tetVec 0) r c + outerEntry (tetVec 1) (tetVec 1) r c +
      outerEntry (tetVec 2) (tetVec 2) r c + outerEntry (tetVec 3) (tetVec 3) r c =
      if r = c then 4 else 0) := by
  decide