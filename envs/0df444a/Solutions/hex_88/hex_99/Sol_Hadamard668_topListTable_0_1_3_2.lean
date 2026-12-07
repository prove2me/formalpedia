-- Prove2me | solution 2 for Hadamard668.topListTable_0_1_3
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:15:00.738742+00:00
-- url     : https://prove2.me/submissions/bfbb9944-2336-4454-9e0a-f162108663bd

import Definitions.hex_e3.hex_99.Def_Hadamard668_CertificateData
import Definitions.hex_89.hex_3f.Def_Hadamard668_CorrelationData
import Mathlib
import Definitions.hex_f8.hex_95.Def_Hadamard668_ListCorrelationProof
set_option autoImplicit true
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open Hadamard668
theorem solution :
    topListTable 0 1 3 = topExpectedTable 0 1 3 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
