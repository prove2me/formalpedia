-- Prove2me | solution 2 for Hadamard668.topListTable_1_3_0
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:15:00.266864+00:00
-- url     : https://prove2.me/submissions/190b15a5-0817-44ae-ad46-98b2b393000d

import Definitions.hex_e3.hex_99.Def_Hadamard668_CertificateData
import Definitions.hex_89.hex_3f.Def_Hadamard668_CorrelationData
import Mathlib
import Definitions.hex_f8.hex_95.Def_Hadamard668_ListCorrelationProof
set_option autoImplicit true
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open Hadamard668
theorem solution :
    topListTable 1 3 0 = topExpectedTable 1 3 0 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
