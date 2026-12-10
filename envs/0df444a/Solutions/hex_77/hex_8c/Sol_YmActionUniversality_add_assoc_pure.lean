-- Prove2me | solution 1 for YmActionUniversality.add_assoc_pure
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T18:46:24.311464+00:00
-- url     : https://prove2.me/submissions/68748c78-a4ee-4959-be53-60ccda6afcff

import Definitions.hex_4d.hex_a2.Def_ActionUniversalityCerts_9JHSCH

open YmActionUniversality
theorem solution (a b c : Nat) : (a + b) + c = a + (b + c) := by
  omega
