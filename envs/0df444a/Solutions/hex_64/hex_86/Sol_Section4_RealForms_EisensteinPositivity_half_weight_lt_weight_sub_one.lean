-- Prove2me | solution 1 for Section4.RealForms.EisensteinPositivity.half_weight_lt_weight_sub_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T07:57:14.352562+00:00
-- url     : https://prove2.me/submissions/19d72faf-53e8-4a00-832e-f5ab3a5cb1d2

import Definitions.hex_44.hex_f5.Def_Section4_EisensteinDecomposition
import Mathlib.NumberTheory.ZetaValues
import Definitions.hex_2a.hex_10.Def_Section4_EisensteinPositivity

set_option autoImplicit false
open scoped MatrixGroups UpperHalfPlane
open Section4 Section4.RealForms
open UpperHalfPlane
open Section4.RealForms.EisensteinPositivity
namespace Section4.RealForms.EisensteinPositivity
theorem _root_.solution (k : ℕ) (hkpos : 0 < k) (hk4 : k % 4 = 0) :
    (k : ℝ) / 2 < (k : ℝ) - 1 := by
  have hkreal : (4 : ℝ) ≤ k := by
    exact_mod_cast AdmissibleWeight.four_le hkpos hk4
  linarith
end Section4.RealForms.EisensteinPositivity
