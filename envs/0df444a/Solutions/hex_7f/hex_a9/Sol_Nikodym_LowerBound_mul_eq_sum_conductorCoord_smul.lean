-- Prove2me | solution 1 for Nikodym.LowerBound.mul_eq_sum_conductorCoord_smul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T02:31:12.93813+00:00
-- url     : https://prove2.me/submissions/6364fab4-21b7-450c-8a63-8046333ee962

import Definitions.hex_97.hex_42.Def_Nikodym_LowerBound_Algebra_FreeFiber
import Definitions.hex_1b.hex_d4.Def_Nikodym_LowerBound_Algebra_GradedNorm
import Definitions.hex_39.hex_c7.Def_Nikodym_LowerBound_Algebra_Homogenization
import Definitions.hex_82.hex_b4.Def_Nikodym_LowerBound_Algebra_LinearNormalization
import Definitions.hex_0f.hex_ee.Def_Nikodym_LowerBound_Hilbert_DegreeUpper
import Theorems.hex_ee.hex_6b.Thm_Nikodym_LowerBound_smul_eq_sum_conductorCoord_smul

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra
variable {S R : Type*} [CommRing S] [CommRing R] [Algebra S R] {ι : Type*} [Fintype ι]
  {r : ι → R} (hli : LinearIndependent S r) {c : S}
  (hc : ∀ x : R, c • x ∈ Submodule.span S (Set.range r))
namespace Nikodym.LowerBound
theorem _root_.solution (x : R) (j : ι) :
    (c * c) • x * r j = ∑ i, conductorCoord hli hc (c • x * r j) i • r i := by
  rw [← smul_eq_sum_conductorCoord_smul, mul_smul, smul_mul_assoc]
end Nikodym.LowerBound
