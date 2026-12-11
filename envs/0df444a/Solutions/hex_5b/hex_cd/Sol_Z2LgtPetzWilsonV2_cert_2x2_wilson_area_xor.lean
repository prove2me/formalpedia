-- Prove2me | solution 1 for Z2LgtPetzWilsonV2.cert_2x2_wilson_area_xor
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T14:25:06.860227+00:00
-- url     : https://prove2.me/submissions/be1dabd9-8ff0-4f26-a33e-561419d39293

import Definitions.hex_32.hex_8b.Def_Z2LgtPetzWilsonV2_9GV8T9

open Z2LgtPetzWilsonV2

theorem solution : linkMask2x2 ⟨15, by decide⟩ =
      (1 <<< 0) + (1 <<< 2) + (1 <<< 3) + (1 <<< 5) +
      (1 <<< 6) + (1 <<< 7) + (1 <<< 10) + (1 <<< 11) := by decide +kernel
