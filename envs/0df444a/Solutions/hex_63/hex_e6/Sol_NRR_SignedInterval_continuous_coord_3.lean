-- Prove2me | solution 3 for NRR.SignedInterval.continuous_coord
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:38:15.468536+00:00
-- url     : https://prove2.me/submissions/df986696-0df2-4571-b318-e15ee2fb8a8d

import Definitions.hex_1f.hex_92.Def_NRR_Multivalued_PhaseInterfaces
import Definitions.hex_ba.hex_7b.Def_NRR_Multivalued_SignedInterval
set_option autoImplicit true
open NRR
open NRR.SignedInterval
theorem solution : Continuous (coord : SignedInterval → ℝ) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold SignedInterval; first | fun_prop | continuity | measurability | simp_all | aesop)
