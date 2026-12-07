-- Prove2me | solution 2 for Hadamard668.topListTable_3_2_1
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:14:58.940573+00:00
-- url     : https://prove2.me/submissions/f415c042-9fc1-417d-b0c2-5cf1591d3c8e

import Definitions.hex_e3.hex_99.Def_Hadamard668_CertificateData
import Definitions.hex_89.hex_3f.Def_Hadamard668_CorrelationData
import Mathlib
import Definitions.hex_f8.hex_95.Def_Hadamard668_ListCorrelationProof
set_option autoImplicit true
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open Hadamard668
theorem solution :
    topListTable 3 2 1 = topExpectedTable 3 2 1 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
