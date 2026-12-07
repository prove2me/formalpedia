-- Prove2me | solution 2 for Hadamard668.topListTable_1_0_2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:15:00.505151+00:00
-- url     : https://prove2.me/submissions/b22ed850-3e8a-43f5-93c1-42e2f7c2d1d9

import Definitions.hex_e3.hex_99.Def_Hadamard668_CertificateData
import Definitions.hex_89.hex_3f.Def_Hadamard668_CorrelationData
import Mathlib
import Definitions.hex_f8.hex_95.Def_Hadamard668_ListCorrelationProof
set_option autoImplicit true
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open Hadamard668
theorem solution :
    topListTable 1 0 2 = topExpectedTable 1 0 2 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
