-- Prove2me | solution 1 for Hadamard668.baseBlockList_length
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T09:22:12.594791+00:00
-- url     : https://prove2.me/submissions/bd9e5d89-4a81-4a2b-92a0-ea5748c13ac3

import Definitions.hex_ea.hex_77.Def_Hadamard668_CompactDistanceProof
import Definitions.hex_5b.hex_5e.Def_Hadamard668_MatrixProof

set_option autoImplicit true
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open scoped BigOperators
open Hadamard668
namespace Hadamard668
theorem _root_.solution {a q : Nat} (ha : a < 4) (hq : q < 4) :
    (baseBlockList a q).length = 166 := by
  interval_cases a <;> interval_cases q <;> decide
end Hadamard668
