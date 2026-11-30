-- Prove2me | solution 1 for Section4.RealForms.NonnegativityBound.A_eq_one_of_no_negative
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T09:29:09.386423+00:00
-- url     : https://prove2.me/submissions/e3b7c68a-4b91-4524-a2e4-a51f8b8be30c

import Definitions.hex_f4.hex_a0.Def_Section4_FiniteDetermination
import Mathlib.NumberTheory.ModularForms.LevelOne.GradedRing
import Definitions.hex_66.hex_03.Def_Section4_NonnegativityBound
import Theorems.hex_42.hex_2b.Thm_Section4_RealForms_NonnegativityBound_A_pos
import Theorems.hex_92.hex_2e.Thm_Section4_RealForms_NonnegativityBound_A_le_of_pos_of_isNonnegativityBound

set_option autoImplicit false
open Set
open scoped MatrixGroups UpperHalfPlane
open Section4 Section4.RealForms
open UpperHalfPlane
open Section4.RealForms.NonnegativityBound
namespace Section4.RealForms.NonnegativityBound
theorem _root_.solution (k : ℕ) (hkpos : 0 < k) (hk4 : k % 4 = 0)
    (hempty : ¬ HasNegativeNormalizedForm k) : A k = 1 := by
  have hone : IsNonnegativityBound k 1 := by
    intro f _ n
    exact le_of_not_gt fun hn ↦ hempty ⟨f, n, hn⟩
  have hAle : A k ≤ 1 :=
    A_le_of_pos_of_isNonnegativityBound k hkpos hk4 one_pos hone
  exact Nat.le_antisymm hAle (A_pos k)
end Section4.RealForms.NonnegativityBound
