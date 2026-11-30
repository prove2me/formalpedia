-- Prove2me | solution 1 for Section4.RealForms.EisensteinPositivity.scale_mul_pow_le_eisensteinCoeff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T07:54:08.004385+00:00
-- url     : https://prove2.me/submissions/b0699baa-0b76-49b0-b9f7-68b822cc13ae

import Definitions.hex_44.hex_f5.Def_Section4_EisensteinDecomposition
import Mathlib.NumberTheory.ZetaValues
import Definitions.hex_2a.hex_10.Def_Section4_EisensteinPositivity
import Theorems.hex_53.hex_1d.Thm_Section4_RealForms_EisensteinPositivity_eisensteinScale_pos
import Theorems.hex_dd.hex_fc.Thm_Section4_RealForms_EisensteinPositivity_eisensteinCoeff_eq_scale_mul_sigma
import Theorems.hex_1f.hex_5c.Thm_Section4_RealForms_EisensteinPositivity_pow_le_sigma

set_option autoImplicit false
open scoped MatrixGroups UpperHalfPlane
open Section4 Section4.RealForms
open UpperHalfPlane
open Section4.RealForms.EisensteinPositivity
namespace Section4.RealForms.EisensteinPositivity
theorem _root_.solution (k : ℕ) (hkpos : 0 < k)
    (hk4 : k % 4 = 0) (n : ℕ) (hn : 0 < n) :
    eisensteinScale k * (n : ℝ) ^ (k - 1) ≤
      EisensteinDecomposition.eisensteinCoeff k hkpos hk4 n := by
  rw [eisensteinCoeff_eq_scale_mul_sigma k hkpos hk4 n hn.ne']
  apply mul_le_mul_of_nonneg_left _ (eisensteinScale_pos k hkpos hk4).le
  exact_mod_cast pow_le_sigma (k - 1) n hn.ne'
end Section4.RealForms.EisensteinPositivity
