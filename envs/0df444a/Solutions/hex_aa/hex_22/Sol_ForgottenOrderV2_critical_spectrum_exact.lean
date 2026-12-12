-- Prove2me | solution 1 for ForgottenOrderV2.critical_spectrum_exact
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T02:31:11.874705+00:00
-- url     : https://prove2.me/submissions/10306e7a-a467-4228-90d9-426106f608d6

import Definitions.hex_fe.hex_76.Def_ForgottenOrderV2_9T4RBD

open ForgottenOrderV2

theorem solution :
    let q_id : Int := 0
    let q_pauli_x3 : Int := -64
    let l_sym : Int := 0
    let l_anti : Int := 64
    (q_id * 3 - (l_sym * 3) / 4 = 0) ∧
    (q_id * 3 - (l_anti * 3) / 4 = -48) ∧
    (q_pauli_x3 - (l_sym * 3) / 4 = -64) ∧
    (q_pauli_x3 - (l_anti * 3) / 4 = -112) ∧
    (1 + 1 + 3 + 3 = 8) := by
  decide
