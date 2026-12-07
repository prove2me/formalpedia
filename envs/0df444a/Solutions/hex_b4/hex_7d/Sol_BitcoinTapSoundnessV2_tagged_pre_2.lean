-- Prove2me | solution 2 for BitcoinTapSoundnessV2.tagged_pre
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:16:12.633505+00:00
-- url     : https://prove2.me/submissions/5fe7a507-1c47-4e06-bcc6-7e38f2492f6e

import Definitions.hex_22.hex_d8.Def_BitcoinTapSoundnessV2
import Definitions.hex_0e.hex_d7.Def_BitcoinSer
import Definitions.hex_b7.hex_c3.Def_BitcoinTaproot
open BitcoinTapSoundnessV2 BitcoinSer BitcoinTaproot
theorem solution (t : String) (m : BitcoinSer.Bytes) :
    BitcoinTaproot.tagged t m = BitcoinSer.sha256 (BitcoinTapSoundnessV2.taggedPre t m) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
