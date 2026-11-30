-- Prove2me | solution 1 for Hadamard668.baseListTable_3_3_0_right
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T20:16:37.347267+00:00
-- url     : https://prove2.me/submissions/6a6a4bb5-8aba-4668-a824-ec7bc3abfaee

import Definitions.hex_e3.hex_99.Def_Hadamard668_CertificateData
import Definitions.hex_89.hex_3f.Def_Hadamard668_CorrelationData
import Mathlib
import Definitions.hex_f8.hex_95.Def_Hadamard668_ListCorrelationProof

set_option autoImplicit true
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open Hadamard668
namespace Hadamard668
theorem _root_.solution :
    baseListTable 3 3 0 true = baseExpectedTable 3 3 0 true := by
  decide
end Hadamard668
