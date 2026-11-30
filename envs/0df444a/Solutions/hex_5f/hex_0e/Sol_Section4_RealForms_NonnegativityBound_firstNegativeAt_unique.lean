-- Prove2me | solution 1 for Section4.RealForms.NonnegativityBound.firstNegativeAt_unique
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T09:42:37.819374+00:00
-- url     : https://prove2.me/submissions/a69cb760-16f0-4dda-9e85-f6717f42b98f

import Definitions.hex_f4.hex_a0.Def_Section4_FiniteDetermination
import Mathlib.NumberTheory.ModularForms.LevelOne.GradedRing
import Definitions.hex_66.hex_03.Def_Section4_NonnegativityBound

set_option autoImplicit false
open Set
open scoped MatrixGroups UpperHalfPlane
open Section4 Section4.RealForms
open UpperHalfPlane
open Section4.RealForms.NonnegativityBound
namespace Section4.RealForms.NonnegativityBound
theorem _root_.solution {k : ℤ} {f : RealModularForm k} {m n : ℕ}
    (hm : FirstNegativeAt f m) (hn : FirstNegativeAt f n) : m = n := by
  rcases lt_trichotomy m n with hmn | hmn | hnm
  · exact False.elim ((not_lt_of_ge (hn.2 m hmn)) hm.1)
  · exact hmn
  · exact False.elim ((not_lt_of_ge (hm.2 n hnm)) hn.1)
end Section4.RealForms.NonnegativityBound
