-- Prove2me | solution 1 for Section4.RealForms.NonnegativityBound.isNonnegativityBound_iff_A_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T09:53:37.844331+00:00
-- url     : https://prove2.me/submissions/97a34205-9f24-4eb2-a509-d6d7364ca03c

import Definitions.hex_f4.hex_a0.Def_Section4_FiniteDetermination
import Mathlib.NumberTheory.ModularForms.LevelOne.GradedRing
import Definitions.hex_66.hex_03.Def_Section4_NonnegativityBound
import Theorems.hex_60.hex_45.Thm_Section4_RealForms_NonnegativityBound_A_detects_nonnegativity
import Theorems.hex_92.hex_2e.Thm_Section4_RealForms_NonnegativityBound_A_le_of_pos_of_isNonnegativityBound

set_option autoImplicit false
open Set
open scoped MatrixGroups UpperHalfPlane
open Section4 Section4.RealForms
open UpperHalfPlane
open Section4.RealForms.NonnegativityBound
namespace Section4.RealForms.NonnegativityBound
theorem _root_.solution (k : ℕ) (hkpos : 0 < k)
    (hk4 : k % 4 = 0) {N : ℕ} (hNpos : 0 < N) :
    IsNonnegativityBound k N ↔ A k ≤ N := by
  constructor
  · exact A_le_of_pos_of_isNonnegativityBound k hkpos hk4 hNpos
  · intro hAN
    exact isNonnegativityBound_mono hAN
      (A_detects_nonnegativity k hkpos hk4)
end Section4.RealForms.NonnegativityBound
