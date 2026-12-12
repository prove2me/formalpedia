-- Prove2me | solution 1 for ForgottenOrderV2.echo_and_offblock_constants
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T02:31:13.612172+00:00
-- url     : https://prove2.me/submissions/c4b31f8e-d9fa-427f-b34f-32a5799e538e

import Definitions.hex_fe.hex_76.Def_ForgottenOrderV2_9T4RBD

open ForgottenOrderV2

theorem solution :
    4096 * 45 = 32 * (720 * 8) ∧
    6 * 256 = 64 * 24 ∧
    (4 * 256) * 3 = 128 * 24 ∧
    256 * 3 = 32 * 24 := by
  decide
