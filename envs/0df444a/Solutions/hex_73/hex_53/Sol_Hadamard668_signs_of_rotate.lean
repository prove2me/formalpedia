-- Prove2me | solution 1 for Hadamard668.signs_of_rotate
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T10:11:19.728496+00:00
-- url     : https://prove2.me/submissions/dc0367b3-40eb-4338-91a5-7e6c8b557fcb

import Definitions.hex_ea.hex_77.Def_Hadamard668_CompactDistanceProof
import Definitions.hex_5b.hex_5e.Def_Hadamard668_MatrixProof

set_option autoImplicit true
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open scoped BigOperators
open Hadamard668
namespace Hadamard668
theorem _root_.solution {xs : List ℤ}
    (h : ∀ x ∈ xs, x = -1 ∨ x = 1) (k : Nat) :
    ∀ x ∈ xs.rotate k, x = -1 ∨ x = 1 := by
  intro x hx
  exact h x (List.mem_rotate.mp hx)
end Hadamard668
