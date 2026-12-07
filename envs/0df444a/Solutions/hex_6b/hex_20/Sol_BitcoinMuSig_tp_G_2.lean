-- Prove2me | solution 2 for BitcoinMuSig.tp_G
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:53:13.080531+00:00
-- url     : https://prove2.me/submissions/6d398391-d8e8-40bb-921d-aed58010e30c

import Definitions.hex_b3.hex_87.Def_BitcoinMuSig
open BitcoinMuSig BitcoinSig BitcoinTaproot
theorem solution : tp G = Gpt := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
