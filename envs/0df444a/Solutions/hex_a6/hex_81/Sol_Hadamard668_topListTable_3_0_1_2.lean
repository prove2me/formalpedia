-- Prove2me | solution 2 for Hadamard668.topListTable_3_0_1
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:14:59.097643+00:00
-- url     : https://prove2.me/submissions/c072e62f-e10d-45b9-beac-9c25a798f2d9

import Definitions.hex_e3.hex_99.Def_Hadamard668_CertificateData
import Definitions.hex_89.hex_3f.Def_Hadamard668_CorrelationData
import Mathlib
import Definitions.hex_f8.hex_95.Def_Hadamard668_ListCorrelationProof
set_option autoImplicit true
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open Hadamard668
theorem solution :
    topListTable 3 0 1 = topExpectedTable 3 0 1 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
