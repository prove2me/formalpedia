-- Prove2me | solution 1 for Hadamard668.source_signs_core
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T10:25:33.245803+00:00
-- url     : https://prove2.me/submissions/6e3f1c8a-de12-4ff5-962e-e53295956394

import Definitions.hex_ea.hex_77.Def_Hadamard668_CompactDistanceProof
import Definitions.hex_5b.hex_5e.Def_Hadamard668_MatrixProof
import Theorems.hex_36.hex_4d.Thm_Hadamard668_signs_of_shift
import Theorems.hex_33.hex_53.Thm_Hadamard668_source_signs_left
import Theorems.hex_62.hex_6a.Thm_Hadamard668_source_signs_base

set_option autoImplicit true
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open scoped BigOperators
open Hadamard668
namespace Hadamard668
theorem _root_.solution {a i : Nat} (ha : a < 4) :
    ∀ x ∈ coreRowList a i, x = -1 ∨ x = 1 := by
  intro x hx
  simp only [coreRowList, List.mem_append] at hx
  rcases hx with (((hleft | h0) | h1) | h2) | h3
  · exact source_signs_left ha x hleft
  · exact signs_of_shift (source_signs_base ha (by omega)) _ _ x h0
  · exact signs_of_shift (source_signs_base ha (by omega)) _ _ x h1
  · exact signs_of_shift (source_signs_base ha (by omega)) _ _ x h2
  · exact signs_of_shift (source_signs_base ha (by omega)) _ _ x h3
end Hadamard668
