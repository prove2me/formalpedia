-- Prove2me | solution 1 for Section4.RealForms.NonnegativityBound.exists_normalized_firstNegativeAt_A_of_twelve_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T10:09:11.348293+00:00
-- url     : https://prove2.me/submissions/a90bab35-9f4f-4262-bfcb-8e630c0c213d

import Definitions.hex_f4.hex_a0.Def_Section4_FiniteDetermination
import Mathlib.NumberTheory.ModularForms.LevelOne.GradedRing
import Definitions.hex_66.hex_03.Def_Section4_NonnegativityBound
import Theorems.hex_a7.hex_c1.Thm_Section4_RealForms_NonnegativityBound_hasNegativeNormalizedForm_of_twelve_le
import Theorems.hex_23.hex_98.Thm_Section4_RealForms_NonnegativityBound_exists_normalized_firstNegativeAt_A

set_option autoImplicit false
open Set
open scoped MatrixGroups UpperHalfPlane
open Section4 Section4.RealForms
open UpperHalfPlane
open Section4.RealForms.NonnegativityBound
namespace Section4.RealForms.NonnegativityBound
theorem _root_.solution (k : ℕ) (hkpos : 0 < k)
    (hk4 : k % 4 = 0) (hk12 : 12 ≤ k) :
    ∃ f : NormalizedRealModularForm (k : ℤ),
      NormalizedFirstNegativeAt f (A k) :=
  exists_normalized_firstNegativeAt_A k hkpos hk4
    (hasNegativeNormalizedForm_of_twelve_le k hkpos hk4 hk12)
end Section4.RealForms.NonnegativityBound
