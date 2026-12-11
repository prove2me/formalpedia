-- Prove2me | solution 1 for SLkWildCore.socle_odd_p2_2x2_even_tl
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-11T21:21:43.086033+00:00
-- url     : https://prove2.me/submissions/831afd8b-4afd-4d27-869e-9af93d19d459

import Definitions.hex_3f.hex_40.Def_SLkWildCore_869AMT

open SLkWildCore SLkWildCore.C8Config
theorem solution (p : Int) (s : Int) (hs : s = 1 ∨ s = -1) :
    det2 p s (-s) p % (p * p) = 1 % (p * p) := by
  have e : det2 p s (-s) p = 1 + (p * p) * 1 := by rcases hs with rfl | rfl <;> unfold det2 <;> grind
  rw [e, Int.add_mul_emod_self_left]
