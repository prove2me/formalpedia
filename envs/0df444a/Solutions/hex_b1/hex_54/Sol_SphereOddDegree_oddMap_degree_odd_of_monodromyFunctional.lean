-- Prove2me | solution 1 for SphereOddDegree.oddMap_degree_odd_of_monodromyFunctional
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T13:44:55.702669+00:00
-- url     : https://prove2.me/submissions/d3a35fb5-fd0f-428d-bb9d-2237ce2f1043

import Definitions.hex_29.hex_88.Def_NRR_OddSphereDegree_RPnTopClassAlphaPower
import Definitions.hex_82.hex_0f.Def_NRR_OddSphereDegree_RPnCohomologyRingBridge
import Definitions.hex_67.hex_20.Def_NRR_OddSphereDegree_ModTwoDegreeComparison
import Definitions.hex_d0.hex_83.Def_NRR_OddSphereDegree_ConstructRPAlpha
import Definitions.hex_31.hex_86.Def_NRR_OddSphereDegree_FinalOddMapComparison
import Theorems.hex_8e.hex_2c.Thm_SphereOddDegree_oddMap_degree_odd_of_top_class_comparison
import Theorems.hex_fa.hex_41.Thm_SphereOddDegree_inducedOnRPPullback_rpAlpha
import Theorems.hex_54.hex_9a.Thm_SphereOddDegree_inducedOnRP_cohPullback_cupPow_fixed


set_option autoImplicit true
noncomputable section
open CategoryTheory
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution {n : ℕ}
    (e : SphereTopHomologyIso n) (m : MonodromyFunctional n)
    (f : C(Sphere n, Sphere n)) (hf : IsOddMap f)
    (hne : projPullback n n (cupPowZMod2 (rpAlpha n m) n) ≠ 0)
    (hcmp : spherePullback f n (projPullback n n (cupPowZMod2 (rpAlpha n m) n))
              = projPullback n n (cupPowZMod2 (rpAlpha n m) n) →
            projPullback n n (cupPowZMod2 (rpAlpha n m) n) ≠ 0 →
            (degreeOfIso e f : ZMod 2) = 1) :
    Odd (degreeOfIso e f) := by
  have hfix1 := inducedOnRPPullback_rpAlpha n m f hf
  have hfixn : inducedOnRPPullback f hf n (cupPowZMod2 (rpAlpha n m) n)
      = cupPowZMod2 (rpAlpha n m) n :=
    inducedOnRP_cohPullback_cupPow_fixed f hf (rpAlpha n m) hfix1 n
  exact oddMap_degree_odd_of_top_class_comparison e f hf (cupPowZMod2 (rpAlpha n m) n)
    hfixn hne hcmp
end SphereOddDegree
