-- Prove2me | solution 1 for SphereOddDegree.isUnit_degreeOfIso_homeomorph
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T00:08:24.315132+00:00
-- url     : https://prove2.me/submissions/b47f6e1d-955c-4d0b-88dc-d121259d09bf

import Definitions.hex_61.hex_42.Def_NRR_OddSphereDegree_SphereTopHomology
import Definitions.hex_e1.hex_4e.Def_NRR_OddSphereDegree_Antipodal
import Definitions.hex_8a.hex_60.Def_NRR_OddSphereDegree_DegreeAPIStrengthening
import Theorems.hex_51.hex_32.Thm_SphereOddDegree_degreeOfIso_homeomorph_mul_symm

set_option autoImplicit true
noncomputable section
open CategoryTheory Limits AlgebraicTopology
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution {n : ℕ} (e : SphereTopHomologyIso n)
    (h : Sphere n ≃ₜ Sphere n) :
    IsUnit (degreeOfIso e (h : C(Sphere n, Sphere n))) :=
  IsUnit.of_mul_eq_one _ (degreeOfIso_homeomorph_mul_symm e h)
end SphereOddDegree
