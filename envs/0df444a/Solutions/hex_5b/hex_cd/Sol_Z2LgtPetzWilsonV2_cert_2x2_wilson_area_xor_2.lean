-- Prove2me | solution 2 for Z2LgtPetzWilsonV2.cert_2x2_wilson_area_xor
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T14:26:21.151299+00:00
-- url     : https://prove2.me/submissions/8e82e5cb-b02c-47d6-98e2-5422b2bb73e6

import Definitions.hex_32.hex_8b.Def_Z2LgtPetzWilsonV2_9GV8T9

open Z2LgtPetzWilsonV2

theorem solution :
    linkMask2x2 ⟨15, by decide⟩ =
      (1 <<< 0) + (1 <<< 2) + (1 <<< 3) + (1 <<< 5) +
      (1 <<< 6) + (1 <<< 7) + (1 <<< 10) + (1 <<< 11) := by
  decide
