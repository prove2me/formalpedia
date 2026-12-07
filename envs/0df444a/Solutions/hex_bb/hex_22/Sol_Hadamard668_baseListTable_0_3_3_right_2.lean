-- Prove2me | solution 2 for Hadamard668.baseListTable_0_3_3_right
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T09:35:33.607389+00:00
-- url     : https://prove2.me/submissions/cac3bd2e-7249-4140-89c5-c9c3ac80ea4e

import Definitions.hex_e3.hex_99.Def_Hadamard668_CertificateData
import Definitions.hex_89.hex_3f.Def_Hadamard668_CorrelationData
import Mathlib
import Definitions.hex_f8.hex_95.Def_Hadamard668_ListCorrelationProof
set_option autoImplicit true
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open Hadamard668
theorem solution :
    baseListTable 0 3 3 true = baseExpectedTable 0 3 3 true := by 
  first | rfl | exact map_zero _ | exact map_one _ | exact map_add _ _ _ | exact map_sub _ _ _ | exact map_neg _ _ | exact map_mul _ _ _ | exact map_smul _ _ _ | (ext; simp) | simp | ring | omega
