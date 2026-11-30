-- Prove2me | solution 1 for Hadamard668.hammingInt_comm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T10:23:37.763637+00:00
-- url     : https://prove2.me/submissions/c9e6d19e-1689-45e8-be7a-2131883aa687

import Definitions.hex_ea.hex_77.Def_Hadamard668_CompactDistanceProof
import Definitions.hex_5b.hex_5e.Def_Hadamard668_MatrixProof

set_option autoImplicit true
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open scoped BigOperators
open Hadamard668
namespace Hadamard668
theorem _root_.solution {xs ys : List ℤ} :
    hammingInt xs ys = hammingInt ys xs := by
  unfold hammingInt
  rw [List.zipWith_comm]
  have hfun : (fun (b a : ℤ) => if a == b then 0 else 1) =
      (fun (x y : ℤ) => if x == y then 0 else 1) := by
    funext b a
    by_cases h : a = b
    · simp [h]
    · have h' : b ≠ a := Ne.symm h
      simp [h, h']
  rw [hfun]
end Hadamard668
