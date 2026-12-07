-- Prove2me | solution 2 for FunctorialResolution.EmbeddedResolution.EtaleCoordinates.algebraMap_eq_mvPolynomial_map
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T17:26:52.299198+00:00
-- url     : https://prove2.me/submissions/3097b305-76ed-4693-88ed-ea7323b9457c

import Mathlib
import Definitions.hex_87.hex_45.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_EtaleCoordinates
import Definitions.hex_1c.hex_22.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_PolynomialCoordinateExtension
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open FunctorialResolution FunctorialResolution.EmbeddedResolution
open FunctorialResolution.EmbeddedResolution.EtaleCoordinates
open MvPolynomial
variable (k : Type*) [CommRing k] (ι κ : Type*) (S : Type*) [CommRing S]
  [Algebra (MvPolynomial ι k) S]
attribute [local instance] mapCoeffAlgebra
theorem solution (p : MvPolynomial κ (MvPolynomial ι k)) :
    algebraMap (MvPolynomial κ (MvPolynomial ι k)) (MvPolynomial κ S) p
      = MvPolynomial.map (algebraMap (MvPolynomial ι k) S) p := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
