-- Prove2me | solution 1 for Hadamard668.topRowList_length
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T10:04:50.979622+00:00
-- url     : https://prove2.me/submissions/739815a1-6171-4131-9dcd-8834da0bd9d1

import Definitions.hex_ea.hex_77.Def_Hadamard668_CompactDistanceProof
import Definitions.hex_5b.hex_5e.Def_Hadamard668_MatrixProof
import Theorems.hex_43.hex_81.Thm_Hadamard668_topPrefixList_length
import Theorems.hex_14.hex_d3.Thm_Hadamard668_topChunkList_length

set_option autoImplicit true
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open scoped BigOperators
open Hadamard668
namespace Hadamard668
theorem _root_.solution {t : Nat} (ht : t < 4) :
    (topRowList t).length = 668 := by
  have h0 := topChunkList_length ht (by omega : 0 < 4)
  have h1 := topChunkList_length ht (by omega : 1 < 4)
  have h2 := topChunkList_length ht (by omega : 2 < 4)
  have h3 := topChunkList_length ht (by omega : 3 < 4)
  simp [topRowList, topPrefixList_length ht, h0, h1, h2, h3]
end Hadamard668
