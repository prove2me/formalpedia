-- Prove2me | solution 2 for ForgottenOrderV2.critical_spectrum_exact
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T02:35:31.473593+00:00
-- url     : https://prove2.me/submissions/1a71adb8-a9ab-48fe-a5fd-7160ba336760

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
