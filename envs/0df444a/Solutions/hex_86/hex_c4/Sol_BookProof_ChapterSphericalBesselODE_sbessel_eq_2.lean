-- Prove2me | solution 2 for BookProof.ChapterSphericalBesselODE.sbessel_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:18:32.874746+00:00
-- url     : https://prove2.me/submissions/2ca56ee7-24df-498e-a4c2-198875f0154d

-- Generated from ChapterSphericalBesselODE.lean — theorem BookProof.ChapterSphericalBesselODE.sbessel_eq
import Mathlib
import Definitions.hex_98.hex_b9.Def_ChapterSphericalBesselODE
import Definitions.hex_94.hex_4b.Def_ChapterSphericalBessel
open BookProof.ChapterSphericalBessel
open BookProof.ChapterSphericalBesselODE



open BookProof.ChapterSphericalBessel
theorem solution (l : ℕ) (r : ℝ) : sbessel l r = r ^ l * gIter l r := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
