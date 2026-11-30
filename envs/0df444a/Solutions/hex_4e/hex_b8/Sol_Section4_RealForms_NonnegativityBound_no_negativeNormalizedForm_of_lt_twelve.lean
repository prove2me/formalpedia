-- Prove2me | solution 1 for Section4.RealForms.NonnegativityBound.no_negativeNormalizedForm_of_lt_twelve
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T09:50:35.86414+00:00
-- url     : https://prove2.me/submissions/9723104c-ed08-49e0-bfe8-ec45ad654d13

import Definitions.hex_f4.hex_a0.Def_Section4_FiniteDetermination
import Mathlib.NumberTheory.ModularForms.LevelOne.GradedRing
import Definitions.hex_66.hex_03.Def_Section4_NonnegativityBound
import Theorems.hex_a3.hex_89.Thm_Section4_RealForms_NonnegativityBound_normalized_coeff_nonneg_of_lt_twelve

set_option autoImplicit false
open Set
open scoped MatrixGroups UpperHalfPlane
open Section4 Section4.RealForms
open UpperHalfPlane
open Section4.RealForms.NonnegativityBound
namespace Section4.RealForms.NonnegativityBound
theorem _root_.solution (k : ℕ) (hkpos : 0 < k)
    (hk4 : k % 4 = 0) (hk12 : k < 12) :
    ¬ HasNegativeNormalizedForm k := by
  rintro ⟨f, n, hn⟩
  exact (not_lt_of_ge (normalized_coeff_nonneg_of_lt_twelve k hkpos hk4 hk12 f n)) hn
end Section4.RealForms.NonnegativityBound
