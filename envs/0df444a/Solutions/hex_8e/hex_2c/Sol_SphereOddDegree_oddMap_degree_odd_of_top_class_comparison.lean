-- Prove2me | solution 1 for SphereOddDegree.oddMap_degree_odd_of_top_class_comparison
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T13:38:02.072882+00:00
-- url     : https://prove2.me/submissions/20c29651-2685-45e7-96c7-8c3acc71c6e5

import Definitions.hex_29.hex_88.Def_NRR_OddSphereDegree_RPnTopClassAlphaPower
import Definitions.hex_82.hex_0f.Def_NRR_OddSphereDegree_RPnCohomologyRingBridge
import Definitions.hex_67.hex_20.Def_NRR_OddSphereDegree_ModTwoDegreeComparison
import Definitions.hex_d0.hex_83.Def_NRR_OddSphereDegree_ConstructRPAlpha
import Definitions.hex_31.hex_86.Def_NRR_OddSphereDegree_FinalOddMapComparison
import Theorems.hex_da.hex_c6.Thm_SphereOddDegree_oddMap_degree_mod_two_eq_one_of_top_class_comparison
import Theorems.hex_b5.hex_71.Thm_SphereOddDegree_degreeOfIso_intCast_zmodTwo_eq_one_iff_odd


set_option autoImplicit true
noncomputable section
open CategoryTheory
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution {n : ℕ}
    (e : SphereTopHomologyIso n) (f : C(Sphere n, Sphere n)) (hf : IsOddMap f)
    (a : rpCohomology n n)
    (hfix : inducedOnRPPullback f hf n a = a)
    (hne : projPullback n n a ≠ 0)
    (hcmp : spherePullback f n (projPullback n n a) = projPullback n n a →
            projPullback n n a ≠ 0 → (degreeOfIso e f : ZMod 2) = 1) :
    Odd (degreeOfIso e f) :=
  (degreeOfIso_intCast_zmodTwo_eq_one_iff_odd e f).mp
    (oddMap_degree_mod_two_eq_one_of_top_class_comparison e f hf a hfix hne hcmp)
end SphereOddDegree
