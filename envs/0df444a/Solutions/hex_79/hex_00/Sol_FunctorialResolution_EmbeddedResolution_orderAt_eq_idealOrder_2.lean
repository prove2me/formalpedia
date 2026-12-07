-- Prove2me | solution 2 for FunctorialResolution.EmbeddedResolution.orderAt_eq_idealOrder
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:36:48.931427+00:00
-- url     : https://prove2.me/submissions/1f937989-4e2f-4b83-8946-073c1fb2e344

import Mathlib
import Definitions.hex_78.hex_14.Def_Development_ResolutionOfSingularities_EmbeddedResolution_DerivativeIdeal_IdealOrder
import Definitions.hex_2d.hex_ef.Def_Development_ResolutionOfSingularities_Foundations_Schemes_AffineOpens
import Definitions.hex_49.hex_ba.Def_Development_ResolutionOfSingularities_EmbeddedResolution_DerivativeIdeal_IdealSheafOrder
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open FunctorialResolution FunctorialResolution.EmbeddedResolution
open AlgebraicGeometry TopologicalSpace
universe u
variable {X : Scheme.{u}}
theorem solution (I : X.IdealSheafData) (x : X) :
    orderAt I x = idealOrder (stalkIdeal I x) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
