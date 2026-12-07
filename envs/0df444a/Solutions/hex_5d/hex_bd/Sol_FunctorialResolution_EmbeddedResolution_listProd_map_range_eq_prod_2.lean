-- Prove2me | solution 2 for FunctorialResolution.EmbeddedResolution.listProd_map_range_eq_prod
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:18:25.543268+00:00
-- url     : https://prove2.me/submissions/8a0ba09b-fb14-4b4f-a6a6-5d301f440ec2

import Mathlib
import Definitions.hex_f1.hex_3c.Def_Development_ResolutionOfSingularities_EmbeddedResolution_DerivativeIdeal_DerivativeIdeal
import Definitions.hex_c0.hex_2d.Def_Development_ResolutionOfSingularities_EmbeddedResolution_MaximalContactHypersurfaces_TunedIdeal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open FunctorialResolution FunctorialResolution.EmbeddedResolution
theorem solution {M : Type*} [CommMonoid M] (f : ℕ → M) (m : ℕ) :
    (List.map f (List.range m)).prod = ∏ j ∈ Finset.range m, f j := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
