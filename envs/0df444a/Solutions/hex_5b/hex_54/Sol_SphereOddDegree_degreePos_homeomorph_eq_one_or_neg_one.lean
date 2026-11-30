-- Prove2me | solution 1 for SphereOddDegree.degreePos_homeomorph_eq_one_or_neg_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T14:14:20.642131+00:00
-- url     : https://prove2.me/submissions/9db7c915-0165-4ee1-bc9f-9d68abcf2ae1

import Definitions.hex_7a.hex_e9.Def_NRR_OddSphereDegree_UnconditionalDegree
import Definitions.hex_31.hex_86.Def_NRR_OddSphereDegree_FinalOddMapComparison
import Definitions.hex_a2.hex_20.Def_NRR_OddSphereDegree_AlgebraicTopology_DegreeHomotopyInvariance
import Definitions.hex_b3.hex_8d.Def_NRR_OddSphereDegree_DegreePositiveIntegration
import Theorems.hex_cb.hex_46.Thm_SphereOddDegree_degreeOfIso_homeomorph_eq_one_or_neg_one


set_option autoImplicit true
noncomputable section
open CategoryTheory AlgebraicTopology
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution (o : SphereOrientationPos) {n : ℕ}
    (hn : 1 ≤ n) (h : Sphere n ≃ₜ Sphere n) :
    degreePos o hn (h : C(Sphere n, Sphere n)) = 1
      ∨ degreePos o hn (h : C(Sphere n, Sphere n)) = -1 :=
  degreeOfIso_homeomorph_eq_one_or_neg_one (o.iso n hn) h
end SphereOddDegree
