-- Prove2me | solution 1 for Hadamard668.topListTable_2_2_0
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T20:23:31.839606+00:00
-- url     : https://prove2.me/submissions/a9b7903f-5c88-45c0-8726-a1c028364dd1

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
    topListTable 2 2 0 = topExpectedTable 2 2 0 := by
  decide
end Hadamard668
