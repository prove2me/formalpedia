-- Prove2me | solution 1 for Airr_9FWRP4.naive_block_amplification_identity
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T00:27:10.274448+00:00
-- url     : https://prove2.me/submissions/0478fb6e-fa50-460f-a126-fc1df45d14dc

import Mathlib.Tactic.Ring
theorem solution (D E Delta : Nat) :
    (D + E) * (D + Delta) = (D + Delta + E) * D + E * Delta := by ring
