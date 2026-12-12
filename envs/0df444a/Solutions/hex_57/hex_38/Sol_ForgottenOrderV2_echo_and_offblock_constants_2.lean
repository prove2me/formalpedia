-- Prove2me | solution 2 for ForgottenOrderV2.echo_and_offblock_constants
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T02:34:58.57095+00:00
-- url     : https://prove2.me/submissions/4ff0fdb6-a308-415a-b46a-26d976b1cb8c

import Definitions.hex_fe.hex_76.Def_ForgottenOrderV2_9T4RBD

open ForgottenOrderV2

theorem solution :
    -- Theorem 7.2: (4^6) / (720 * 4^(3/2)) = 4096 / (720 * 8) = 32 / 45
    4096 * 45 = 32 * (720 * 8) ∧
    -- Theorem 8.1 multinomial constants:
    -- C(4,2) * 4^4 / 24 = 64, C(4,1) * 4^4 / 24 = 128/3, 4^4 / 24 = 32/3
    6 * 256 = 64 * 24 ∧
    (4 * 256) * 3 = 128 * 24 ∧
    256 * 3 = 32 * 24 := by
  decide
