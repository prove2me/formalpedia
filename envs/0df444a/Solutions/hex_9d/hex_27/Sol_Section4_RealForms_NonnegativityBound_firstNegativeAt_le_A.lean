-- Prove2me | solution 1 for Section4.RealForms.NonnegativityBound.firstNegativeAt_le_A
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T10:01:27.984146+00:00
-- url     : https://prove2.me/submissions/8efccbcf-07d1-4341-963e-5e17ebdae06d

import Definitions.hex_f4.hex_a0.Def_Section4_FiniteDetermination
import Mathlib.NumberTheory.ModularForms.LevelOne.GradedRing
import Definitions.hex_66.hex_03.Def_Section4_NonnegativityBound
import Theorems.hex_67.hex_f8.Thm_Section4_RealForms_NonnegativityBound_realModularForm_nonnegative_of_nonnegative_up_to_A

set_option autoImplicit false
open Set
open scoped MatrixGroups UpperHalfPlane
open Section4 Section4.RealForms
open UpperHalfPlane
open Section4.RealForms.NonnegativityBound
namespace Section4.RealForms.NonnegativityBound
theorem _root_.solution (k : ℕ) (hkpos : 0 < k) (hk4 : k % 4 = 0)
    {f : RealModularForm (k : ℤ)} {n : ℕ} (hn : FirstNegativeAt f n) :
    n ≤ A k := by
  by_contra hnle
  have hAn : A k < n := Nat.lt_of_not_ge hnle
  have hinitial : ∀ m, m ≤ A k →
      0 ≤ RealModularForm.coeff f m := by
    intro m hmA
    exact hn.2 m (hmA.trans_lt hAn)
  have hall := realModularForm_nonnegative_of_nonnegative_up_to_A
    k hkpos hk4 f hinitial
  exact (not_lt_of_ge (hall n)) hn.1
end Section4.RealForms.NonnegativityBound
