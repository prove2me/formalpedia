-- Prove2me | solution 1 for V7.Stage5AboveTwoLowerResume.exactPairLocality_lowerKernelPhi
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T17:09:01.381716+00:00
-- url     : https://prove2.me/submissions/dacabe5e-6152-4291-85c9-658b7679196e

import Definitions.hex_dd.hex_6d.Def_V7_Proofs_Stage5AboveTwoLowerResume_InfimalAttainment
import Definitions.hex_c5.hex_e7.Def_V7_Proofs_Stage5AboveTwoLowerResume_InfimalLocalityClosure
import Theorems.hex_a6.hex_ac.Thm_V7_Stage5AboveTwoLowerResume_neighborhoodStability_lowerKernelPhi
import Theorems.hex_86.hex_8d.Thm_V7_Stage5AboveTwoLower_exact_pair_locality_of_neighborhood_stability


set_option autoImplicit true
open V7 V7.Stage5AboveTwoLowerResume
open Stage5AboveTwoLower
open Stage5AboveTwoLower.S5ARepair
namespace V7.Stage5AboveTwoLowerResume
theorem _root_.solution
    (kernel : SmoothingKernelData p d) {r theta : ℝ}
    (hr : 2 < r) (hrp : r ≤ p) (htheta : 1 < theta)
    (hthetaUpper : theta < 5 / 4) (htr : 2 * theta < r)
    (hkernelPhi : kernel.phi = lowerKernelPhi r theta)
    (hvalue : ∀ (chi : ℝ), 0 < chi → ∀ (ell : Point d → ℝ),
      O3.IsConvexObjective ell → IsOneLipschitz p ell → ∀ x,
      (kernel.smooth chi ell).value x = localSmoothingValue kernel chi ell x)
    (hgradient : SmoothingCoordinateGradientCore kernel) :
    ∀ (chi : ℝ), 0 < chi → ∀ ell₁ ell₂ : Point d → ℝ,
      O3.IsConvexObjective ell₁ → IsOneLipschitz p ell₁ →
      O3.IsConvexObjective ell₂ → IsOneLipschitz p ell₂ →
      ∀ x, (∀ v, lpNorm p v ≤ chi → ell₁ (x + v) = ell₂ (x + v)) →
        (kernel.smooth chi ell₁).observe x =
          (kernel.smooth chi ell₂).observe x :=
by
  exact exact_pair_locality_of_neighborhood_stability kernel hgradient
    (neighborhoodStability_lowerKernelPhi kernel hr hrp htheta hthetaUpper
      htr hkernelPhi hvalue)
end V7.Stage5AboveTwoLowerResume
