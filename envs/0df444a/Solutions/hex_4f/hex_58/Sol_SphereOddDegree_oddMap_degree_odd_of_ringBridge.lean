-- Prove2me | solution 1 for SphereOddDegree.oddMap_degree_odd_of_ringBridge
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T14:02:31.854286+00:00
-- url     : https://prove2.me/submissions/37ac7b88-8814-4a6e-be5f-4fbb09bff2bc

import Definitions.hex_29.hex_88.Def_NRR_OddSphereDegree_RPnTopClassAlphaPower
import Definitions.hex_82.hex_0f.Def_NRR_OddSphereDegree_RPnCohomologyRingBridge
import Definitions.hex_67.hex_20.Def_NRR_OddSphereDegree_ModTwoDegreeComparison
import Definitions.hex_d0.hex_83.Def_NRR_OddSphereDegree_ConstructRPAlpha
import Definitions.hex_31.hex_86.Def_NRR_OddSphereDegree_FinalOddMapComparison
import Theorems.hex_8e.hex_2c.Thm_SphereOddDegree_oddMap_degree_odd_of_top_class_comparison
import Theorems.hex_1a.hex_38.Thm_SphereOddDegree_rpAlpha_power_top_fixed_ne_zero


set_option autoImplicit true
noncomputable section
open CategoryTheory
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution {n : ℕ}
    (e : SphereTopHomologyIso n) (f : C(Sphere n, Sphere n)) (hf : IsOddMap f)
    (Φ : RPnCohomologyToModelHom n)
    (hα_fixed : (inducedOnRPPullback f hf 1).hom Φ.alpha = Φ.alpha)
    (hne : projPullback n n (cupPowZMod2 Φ.alpha n) ≠ 0)
    (hcmp : spherePullback f n (projPullback n n (cupPowZMod2 Φ.alpha n))
              = projPullback n n (cupPowZMod2 Φ.alpha n) →
            projPullback n n (cupPowZMod2 Φ.alpha n) ≠ 0 →
            (degreeOfIso e f : ZMod 2) = 1) :
    Odd (degreeOfIso e f) := by
  obtain ⟨hfix, _hnz⟩ := rpAlpha_power_top_fixed_ne_zero Φ f hf hα_fixed
  exact oddMap_degree_odd_of_top_class_comparison e f hf (cupPowZMod2 Φ.alpha n) hfix hne hcmp
end SphereOddDegree
