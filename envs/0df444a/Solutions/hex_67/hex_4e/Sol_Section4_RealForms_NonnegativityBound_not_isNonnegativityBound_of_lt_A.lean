-- Prove2me | solution 1 for Section4.RealForms.NonnegativityBound.not_isNonnegativityBound_of_lt_A
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T09:36:54.777204+00:00
-- url     : https://prove2.me/submissions/b94668ff-2219-4f34-854e-9778368367ae

import Definitions.hex_f4.hex_a0.Def_Section4_FiniteDetermination
import Mathlib.NumberTheory.ModularForms.LevelOne.GradedRing
import Definitions.hex_66.hex_03.Def_Section4_NonnegativityBound
import Theorems.hex_92.hex_2e.Thm_Section4_RealForms_NonnegativityBound_A_le_of_pos_of_isNonnegativityBound

set_option autoImplicit false
open Set
open scoped MatrixGroups UpperHalfPlane
open Section4 Section4.RealForms
open UpperHalfPlane
open Section4.RealForms.NonnegativityBound
namespace Section4.RealForms.NonnegativityBound
theorem _root_.solution (k : ℕ) (hkpos : 0 < k)
    (hk4 : k % 4 = 0) {N : ℕ} (hNpos : 0 < N) (hNA : N < A k) :
    ¬ IsNonnegativityBound k N := by
  intro hN
  exact (Nat.not_le_of_lt hNA)
    (A_le_of_pos_of_isNonnegativityBound k hkpos hk4 hNpos hN)
end Section4.RealForms.NonnegativityBound
