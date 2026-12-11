-- Prove2me | solution 1 for SLkWildCore.socle_odd_p2_2x2_odd_tl
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-11T21:21:40.784989+00:00
-- url     : https://prove2.me/submissions/dac9df71-d139-430d-8dec-d07d4c19bfff

import Definitions.hex_3f.hex_40.Def_SLkWildCore_869AMT

open SLkWildCore SLkWildCore.C8Config
theorem solution (p : Int) (s : Int) (hs : s = 1 ∨ s = -1) :
    det2 s p p s % (p * p) = 1 % (p * p) := by
  have e : det2 s p p s = 1 + (p * p) * (-1) := by rcases hs with rfl | rfl <;> unfold det2 <;> grind
  rw [e, Int.add_mul_emod_self_left]
