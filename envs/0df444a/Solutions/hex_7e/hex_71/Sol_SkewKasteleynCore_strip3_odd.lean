-- Prove2me | solution 1 for SkewKasteleynCore.strip3_odd
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T14:09:34.333633+00:00
-- url     : https://prove2.me/submissions/1a6685f6-55e1-4a76-8f78-8b37b08cdcd4

import Definitions.hex_7b.hex_b9.Def_SkewKasteleynSNFCore_8VCTZ2
import Theorems.hex_35.hex_5b.Thm_SkewKasteleynCore_strip3_mono_odd_pair

open SkewKasteleynCore

theorem solution (m : Nat) : strip3 m % 2 = 1 :=
  (strip3_mono_odd_pair m).2.1
