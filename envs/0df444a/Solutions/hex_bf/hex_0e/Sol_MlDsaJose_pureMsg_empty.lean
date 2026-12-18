-- Prove2me | solution 1 for MlDsaJose.pureMsg_empty
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-18T02:51:09.779485+00:00
-- url     : https://prove2.me/submissions/bb184aba-c31b-459c-95c1-aff13fd0024f

import Mathlib
import Definitions.hex_88.hex_ea.Def_MlDsaJose

open MlDsaJose

theorem solution (M : List Byte) : pureMsg [] M = some (0 :: 0 :: M) := by
  simp [pureMsg, byteOf]
