-- Prove2me | solution 1 for SLkWildCore.slk_tame_deficit_band
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-11T21:18:54.591553+00:00
-- url     : https://prove2.me/submissions/32bce3ae-25b7-453b-80ca-ce0a7cfa3430

import Definitions.hex_3f.hex_40.Def_SLkWildCore_869AMT

open SLkWildCore SLkWildCore.C8Config
theorem solution (k : Nat) (hk : k ≥ 3) :
    2 * k + 1 ≤ 3 * (2 * k - 2) ∧ 2 * (2 * k - 2) > 2 * k + 1 := by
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
