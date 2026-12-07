-- Prove2me | solution 2 for Hadamard668.baseListTable_1_0_0_right
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T09:35:32.609489+00:00
-- url     : https://prove2.me/submissions/6c0c4689-9f28-4910-9f76-69a379e4e47e

import Definitions.hex_e3.hex_99.Def_Hadamard668_CertificateData
import Definitions.hex_89.hex_3f.Def_Hadamard668_CorrelationData
import Mathlib
import Definitions.hex_f8.hex_95.Def_Hadamard668_ListCorrelationProof
set_option autoImplicit true
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open Hadamard668
theorem solution :
    baseListTable 1 0 0 true = baseExpectedTable 1 0 0 true := by 
  first | rfl | exact map_zero _ | exact map_one _ | exact map_add _ _ _ | exact map_sub _ _ _ | exact map_neg _ _ | exact map_mul _ _ _ | exact map_smul _ _ _ | (ext; simp) | simp | ring | omega
