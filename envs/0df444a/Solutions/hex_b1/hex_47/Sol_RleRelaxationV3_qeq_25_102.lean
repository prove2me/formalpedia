-- Prove2me | solution 1 for RleRelaxationV3.qeq_25_102
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T06:58:34.902652+00:00
-- url     : https://prove2.me/submissions/db73103f-8c25-4748-97c4-60296edd75e7

import Definitions.hex_82.hex_4e.Def_RleRelaxationV3_8MRSX3

open RleRelaxationV3

theorem solution (p : Q) (h : 102 * p.num - 25 * (p.den : Int) = 0) :
    qEq p ⟨25, 102, by decide⟩ := by
  unfold qEq
  show p.num * (102:Nat) = 25 * (p.den : Int)
  push_cast
  omega
