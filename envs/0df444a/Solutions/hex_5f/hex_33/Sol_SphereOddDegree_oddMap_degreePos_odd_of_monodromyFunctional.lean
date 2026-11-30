-- Prove2me | solution 1 for SphereOddDegree.oddMap_degreePos_odd_of_monodromyFunctional
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T19:35:55.670694+00:00
-- url     : https://prove2.me/submissions/96a06edb-64a3-4a80-967d-d697a7ac441e

import Definitions.hex_7a.hex_e9.Def_NRR_OddSphereDegree_UnconditionalDegree
import Definitions.hex_31.hex_86.Def_NRR_OddSphereDegree_FinalOddMapComparison
import Definitions.hex_a2.hex_20.Def_NRR_OddSphereDegree_AlgebraicTopology_DegreeHomotopyInvariance
import Definitions.hex_b3.hex_8d.Def_NRR_OddSphereDegree_DegreePositiveIntegration
import Theorems.hex_b1.hex_54.Thm_SphereOddDegree_oddMap_degree_odd_of_monodromyFunctional


set_option autoImplicit true
noncomputable section
open CategoryTheory AlgebraicTopology
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution (o : SphereOrientationPos)
    {n : ℕ} (hn : 1 ≤ n) (m : MonodromyFunctional n)
    (f : C(Sphere n, Sphere n)) (hf : IsOddMap f)
    (hne : projPullback n n (cupPowZMod2 (rpAlpha n m) n) ≠ 0)
    (hcmp : spherePullback f n (projPullback n n (cupPowZMod2 (rpAlpha n m) n))
              = projPullback n n (cupPowZMod2 (rpAlpha n m) n) →
            projPullback n n (cupPowZMod2 (rpAlpha n m) n) ≠ 0 →
            (degreePos o hn f : ZMod 2) = 1) :
    Odd (degreePos o hn f) :=
  oddMap_degree_odd_of_monodromyFunctional (o.iso n hn) m f hf hne hcmp
end SphereOddDegree
