-- Prove2me | solution 1 for Hadamard668.source_signs_base
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T10:12:54.537442+00:00
-- url     : https://prove2.me/submissions/38310a1d-803f-4be3-a50e-4c8bc6eeee14

import Definitions.hex_ea.hex_77.Def_Hadamard668_CompactDistanceProof
import Definitions.hex_5b.hex_5e.Def_Hadamard668_MatrixProof
import Theorems.hex_e2.hex_ca.Thm_Hadamard668_signs_of_all

set_option autoImplicit true
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open scoped BigOperators
open Hadamard668
namespace Hadamard668
theorem _root_.solution {a q : Nat} (ha : a < 4) (hq : q < 4) :
    ∀ x ∈ baseBlockList a q, x = -1 ∨ x = 1 := by
  have h : (baseBlockList a q).all signOK = true := by
    interval_cases a <;> interval_cases q <;> decide
  exact signs_of_all h
end Hadamard668
