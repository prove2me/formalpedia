-- Prove2me | solution 1 for SLkWildCore.sl2_at_36_reaches_ten
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-11T21:20:40.06739+00:00
-- url     : https://prove2.me/submissions/35aa136b-c015-408a-b501-9c070f8238ec

import Definitions.hex_3f.hex_40.Def_SLkWildCore_869AMT

open SLkWildCore SLkWildCore.C8Config
theorem solution : weightedWildScore10 36 = 10 := by
  first
    | decide
    | rfl
    | (intros; omega)
    | (simp only []; omega)
    | (refine ⟨?_, ?_⟩ <;> omega)
    | (intro r; simp only []; omega)
    | decide +kernel
    | (unfold det2 det3; grind)
    | (unfold det2; grind)
    | (unfold det3 det2; grind)
    | (intros; unfold det2 at *; grind)
    | (rcases hs with rfl | rfl <;> unfold det2 <;> (rw [Int.emod_emod_of_dvd] <;> grind))
    | grind
    | (intros; grind)
