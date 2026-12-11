-- Prove2me | solution 1 for SLkWildCore.sl3_mod6_completely_wild
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-11T21:18:52.66524+00:00
-- url     : https://prove2.me/submissions/b3662781-978c-49b4-827d-a517c7c38902

import Definitions.hex_3f.hex_40.Def_SLkWildCore_869AMT

open SLkWildCore SLkWildCore.C8Config
theorem solution : checkSL3Mod6 = true := by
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
