-- Prove2me | solution 1 for V7.Stage5AboveTwoLowerResume.neighborhoodStability_lowerKernelPhi
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T17:07:02.499103+00:00
-- url     : https://prove2.me/submissions/80fa93f2-2770-4f47-b6e5-8044329a12c1

import Definitions.hex_dd.hex_6d.Def_V7_Proofs_Stage5AboveTwoLowerResume_InfimalAttainment
import Definitions.hex_c5.hex_e7.Def_V7_Proofs_Stage5AboveTwoLowerResume_InfimalLocalityClosure
import Theorems.hex_55.hex_ee.Thm_V7_Stage5AboveTwoLowerResume_localSmoothingValue_eventually_eq_lowerKernelPhi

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
      (kernel.smooth chi ell).value x = localSmoothingValue kernel chi ell x) :
    LocalSmoothingNeighborhoodStability kernel := by
  intro chi hchi ell₁ ell₂ hconvex₁ hlip₁ hconvex₂ hlip₂ x heq
  have hlocal := localSmoothingValue_eventually_eq_lowerKernelPhi kernel hr hrp
    htheta hthetaUpper htr hchi hkernelPhi ell₁ ell₂ hlip₁ hlip₂ x heq
  filter_upwards [hlocal] with y hy
  rw [hvalue chi hchi ell₁ hconvex₁ hlip₁ y,
    hvalue chi hchi ell₂ hconvex₂ hlip₂ y]
  exact hy
end V7.Stage5AboveTwoLowerResume
