-- Prove2me | solution 2 for SLkWildCore.socle_odd_p2_2x2_even_tl
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T21:22:34.796548+00:00
-- url     : https://prove2.me/submissions/8a561dfa-b0d0-4e27-884e-c3bc395188fb

import Definitions.hex_3f.hex_40.Def_SLkWildCore_869AMT

open SLkWildCore SLkWildCore.C8Config

theorem solution (p : Int) (s : Int) (hs : s = 1 ∨ s = -1) :
    det2 p s (-s) p % (p * p) = 1 % (p * p) := by
  unfold det2
  rcases hs with rfl | rfl
  · have h : p * p - 1 * (-1) = p * p + 1 := by omega
    rw [h, Int.add_emod, Int.emod_self]
    simp
  · have h : p * p - (-1) * (- -1) = p * p + 1 := by omega
    rw [h, Int.add_emod, Int.emod_self]
    simp
