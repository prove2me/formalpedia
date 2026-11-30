-- Prove2me | solution 1 for Hadamard668.row_core_bounds
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T09:27:06.245815+00:00
-- url     : https://prove2.me/submissions/7327039d-1cce-43d0-841b-3f808b01afae

import Definitions.hex_ea.hex_77.Def_Hadamard668_CompactDistanceProof
import Definitions.hex_5b.hex_5e.Def_Hadamard668_MatrixProof

set_option autoImplicit true
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open scoped BigOperators
open Hadamard668
namespace Hadamard668
theorem _root_.solution {r : Nat} (hr4 : 4 ≤ r) (hr : r < 668) :
    (r - 4) / 166 < 4 ∧ (r - 4) % 166 < 166 := by
  omega
end Hadamard668
