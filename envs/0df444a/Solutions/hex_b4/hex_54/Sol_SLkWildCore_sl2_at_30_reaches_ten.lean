-- Prove2me | solution 1 for SLkWildCore.sl2_at_30_reaches_ten
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-11T21:20:41.270343+00:00
-- url     : https://prove2.me/submissions/84927c1e-4eee-4e7d-bd00-b7ff06854f71

import Definitions.hex_3f.hex_40.Def_SLkWildCore_869AMT

open SLkWildCore SLkWildCore.C8Config
theorem solution : weightedWildScore10 30 = 12 := by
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
