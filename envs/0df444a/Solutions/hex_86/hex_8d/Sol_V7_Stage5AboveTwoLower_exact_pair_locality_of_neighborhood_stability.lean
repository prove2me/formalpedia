-- Prove2me | solution 1 for V7.Stage5AboveTwoLower.exact_pair_locality_of_neighborhood_stability
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T16:39:33.522429+00:00
-- url     : https://prove2.me/submissions/e3ca3996-69fa-4e6d-b7f8-7590ad79df8c

import Definitions.hex_8d.hex_89.Def_V7_LowerBoundStatements
import Definitions.hex_11.hex_12.Def_V7_Proofs_Stage5AboveTwoLower_LocalityBridge
import Theorems.hex_5e.hex_b4.Thm_V7_Stage5AboveTwoLower_observe_eq_of_eventually_value_eq

set_option autoImplicit true
open V7 V7.Stage5AboveTwoLower
namespace V7.Stage5AboveTwoLower
theorem _root_.solution
    (kernel : SmoothingKernelData p d)
    (hgradient : SmoothingCoordinateGradientCore kernel)
    (hstable : LocalSmoothingNeighborhoodStability kernel) :
    ∀ (chi : ℝ), 0 < chi → ∀ ell₁ ell₂ : Point d → ℝ,
      O3.IsConvexObjective ell₁ → IsOneLipschitz p ell₁ →
      O3.IsConvexObjective ell₂ → IsOneLipschitz p ell₂ →
      ∀ x, (∀ v, lpNorm p v ≤ chi → ell₁ (x + v) = ell₂ (x + v)) →
        (kernel.smooth chi ell₁).observe x =
          (kernel.smooth chi ell₂).observe x := by
  intro chi hchi ell₁ ell₂ hconvex₁ hlip₁ hconvex₂ hlip₂ x heq
  exact observe_eq_of_eventually_value_eq _ _ x
    (hgradient chi hchi ell₁ hconvex₁ hlip₁)
    (hgradient chi hchi ell₂ hconvex₂ hlip₂)
    (hstable chi hchi ell₁ ell₂ hconvex₁ hlip₁ hconvex₂ hlip₂ x heq)
end V7.Stage5AboveTwoLower
