-- Prove2me | solution 1 for Hadamard668.coreDistance_from_pair
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T10:09:00.411314+00:00
-- url     : https://prove2.me/submissions/999c0c11-72c0-4363-9185-00a9757af6a8

import Definitions.hex_ea.hex_77.Def_Hadamard668_CompactDistanceProof
import Definitions.hex_5b.hex_5e.Def_Hadamard668_MatrixProof

set_option autoImplicit true
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open scoped BigOperators
open Hadamard668
namespace Hadamard668
theorem _root_.solution {a b i j : Nat}
    (hpair : corePairCheckList a b = true)
    (hi : i < 166) (hj : j < 166)
    (hcond : (decide (a < b) || (a == b && decide (i < j))) = true) :
    coreDistanceReducedList a i b j = 334 := by
  have hrow := (List.all_eq_true.mp hpair) i (by simp [hi])
  have hcell := (List.all_eq_true.mp hrow) j (by simp [hj])
  have hbeq : (coreDistanceReducedList a i b j == 334) = true := by
    rw [if_pos hcond] at hcell
    exact hcell
  exact beq_iff_eq.mp hbeq
end Hadamard668
