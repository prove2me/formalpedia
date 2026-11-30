-- Prove2me | solution 1 for Section4.RealForms.EisensteinPositivity.eisensteinCoeff_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T07:54:06.316053+00:00
-- url     : https://prove2.me/submissions/9b49849c-f325-4892-a8e9-6f8bde6c650d

import Definitions.hex_44.hex_f5.Def_Section4_EisensteinDecomposition
import Mathlib.NumberTheory.ZetaValues
import Definitions.hex_2a.hex_10.Def_Section4_EisensteinPositivity
import Theorems.hex_53.hex_1d.Thm_Section4_RealForms_EisensteinPositivity_eisensteinScale_pos
import Theorems.hex_dd.hex_fc.Thm_Section4_RealForms_EisensteinPositivity_eisensteinCoeff_eq_scale_mul_sigma

set_option autoImplicit false
open scoped MatrixGroups UpperHalfPlane
open Section4 Section4.RealForms
open UpperHalfPlane
open Section4.RealForms.EisensteinPositivity
namespace Section4.RealForms.EisensteinPositivity
theorem _root_.solution (k : ℕ) (hkpos : 0 < k) (hk4 : k % 4 = 0)
    (n : ℕ) (hn : 0 < n) :
    0 < EisensteinDecomposition.eisensteinCoeff k hkpos hk4 n := by
  rw [eisensteinCoeff_eq_scale_mul_sigma k hkpos hk4 n hn.ne']
  exact mul_pos (eisensteinScale_pos k hkpos hk4) (by
    exact_mod_cast ArithmeticFunction.sigma_pos (k - 1) n hn.ne')
end Section4.RealForms.EisensteinPositivity
