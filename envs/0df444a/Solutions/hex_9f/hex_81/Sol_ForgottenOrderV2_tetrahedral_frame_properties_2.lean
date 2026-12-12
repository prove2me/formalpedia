-- Prove2me | solution 2 for ForgottenOrderV2.tetrahedral_frame_properties
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T02:34:08.752426+00:00
-- url     : https://prove2.me/submissions/a17fe3d9-48e3-4dc6-b733-381dcb75782d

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
