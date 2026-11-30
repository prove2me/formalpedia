-- Prove2me | solution 1 for SoberonConvexBody.SphereGeometry.integrable_character_framePolynomial
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:12:02.058761+00:00
-- url     : https://prove2.me/submissions/602c6ba8-c48f-40e9-87ae-3b96dc8a46f6

import Definitions.hex_b5.hex_72.Def_SoberonConvexBody_SphereMeasure
import Definitions.hex_1a.hex_ee.Def_SoberonConvexBody_TensorParity
import Definitions.hex_e6.hex_51.Def_SoberonConvexBody_Walsh4
import Definitions.hex_35.hex_7d.Def_SoberonConvexBody_SphereParity
import Theorems.hex_e9.hex_3d.Thm_SoberonConvexBody_SphereGeometry_measurable_coordinateCharacter
import Theorems.hex_a6.hex_ac.Thm_SoberonConvexBody_SphereGeometry_integrable_sign_mul_continuous
import Theorems.hex_3e.hex_17.Thm_SoberonConvexBody_SphereGeometry_continuous_framePolynomial

set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.SphereGeometry
open Set MeasureTheory
open scoped BigOperators
set_option maxRecDepth 20000
set_option maxHeartbeats 0
namespace SoberonConvexBody.SphereGeometry
theorem _root_.solution
    (tau : Real) (q : Fin 4 -> V) (I : Finset (Fin 4)) :
    Integrable (fun u => coordinateCharacter I u * framePolynomial tau q u)
      sphereVolume :=
  integrable_sign_mul_continuous _ _ (measurable_coordinateCharacter I)
    (abs_coordinateCharacter I) (continuous_framePolynomial tau q)
end SoberonConvexBody.SphereGeometry
