-- Prove2me | solution 2 for SLkWildCore.socle_odd_p2_2x2_odd_tl
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T21:22:46.252653+00:00
-- url     : https://prove2.me/submissions/6d4dc546-f026-4dfb-87d5-e2b89b3520eb

import Definitions.hex_3f.hex_40.Def_SLkWildCore_869AMT

open SLkWildCore SLkWildCore.C8Config

theorem solution (p : Int) (s : Int) (hs : s = 1 ∨ s = -1) :
    det2 s p p s % (p * p) = 1 % (p * p) := by
  unfold det2
  rcases hs with rfl | rfl
  · have h : 1 * 1 - p * p = 1 + (-1) * (p * p) := by omega
    rw [h, Int.add_mul_emod_self_right]
  · have h : (-1) * (-1) - p * p = 1 + (-1) * (p * p) := by omega
    rw [h, Int.add_mul_emod_self_right]
