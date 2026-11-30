-- Prove2me | solution 1 for Hadamard668.topRow_hamming_eq_distance
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T10:18:09.182241+00:00
-- url     : https://prove2.me/submissions/47dda62f-ed12-4581-8e49-c6ee0f00b3fc

import Definitions.hex_ea.hex_77.Def_Hadamard668_CompactDistanceProof
import Definitions.hex_5b.hex_5e.Def_Hadamard668_MatrixProof
import Theorems.hex_43.hex_81.Thm_Hadamard668_topPrefixList_length
import Theorems.hex_14.hex_d3.Thm_Hadamard668_topChunkList_length
import Theorems.hex_04.hex_fd.Thm_Hadamard668_hammingInt_append


set_option autoImplicit true
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open scoped BigOperators
open Hadamard668
namespace Hadamard668
theorem _root_.solution {t u : Nat}
    (ht : t < 4) (hu : u < 4) :
    hammingInt (topRowList t) (topRowList u) =
      topTopDistanceList t u := by
  have hpt := topPrefixList_length ht
  have hpu := topPrefixList_length hu
  have hp : (topPrefixList t).length = (topPrefixList u).length := by omega
  have h0t := topChunkList_length ht (by omega : 0 < 4)
  have h1t := topChunkList_length ht (by omega : 1 < 4)
  have h2t := topChunkList_length ht (by omega : 2 < 4)
  have h3t := topChunkList_length ht (by omega : 3 < 4)
  have h0u := topChunkList_length hu (by omega : 0 < 4)
  have h1u := topChunkList_length hu (by omega : 1 < 4)
  have h2u := topChunkList_length hu (by omega : 2 < 4)
  have h3u := topChunkList_length hu (by omega : 3 < 4)
  have h0 : (topChunkList t 0).length = (topChunkList u 0).length := by omega
  have h1 : (topChunkList t 1).length = (topChunkList u 1).length := by omega
  have h2 : (topChunkList t 2).length = (topChunkList u 2).length := by omega
  have h3 : (topChunkList t 3).length = (topChunkList u 3).length := by omega
  rw [topRowList, topRowList]
  simp only [List.append_assoc]
  rw [hammingInt_append hp]
  rw [hammingInt_append h0]
  rw [hammingInt_append h1]
  rw [hammingInt_append h2]
  simp [topTopDistanceList]
  omega
end Hadamard668
