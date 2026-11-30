-- Prove2me | solution 1 for Section4.RealForms.NonnegativityBound.A_le_of_pos_of_isNonnegativityBound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T09:19:08.893366+00:00
-- url     : https://prove2.me/submissions/f560e246-5fc1-4270-a860-15718cd08258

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
theorem _root_.solution (k : ℕ) (hkpos : 0 < k)
    (hk4 : k % 4 = 0) {N : ℕ} (hNpos : 0 < N) (hN : IsNonnegativityBound k N) :
    A k ≤ N := by
  classical
  rw [A, dif_pos ⟨hkpos, hk4⟩]
  exact Nat.find_min' (exists_positive_bound k hkpos hk4) ⟨hNpos, hN⟩
end Section4.RealForms.NonnegativityBound
