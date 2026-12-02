-- Prove2me | solution 1 for Besicovitch.endpoint_angular_stationarity
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T11:24:33.273466+00:00
-- url     : https://prove2.me/submissions/924b3970-70d2-4cdd-991f-d06c9c97fcec

module
public import Definitions.hex_eb.hex_ff.Def_Besicovitch_Certificates_EndpointBridge
public import Definitions.hex_3f.hex_18.Def_Besicovitch_Certificates_RadicalInterval
public import Definitions.hex_ea.hex_93.Def_Besicovitch_SixPoint_WeightedReduction
public import Definitions.hex_e3.hex_6b.Def_Besicovitch_SixPoint_EndpointWeights
public import Theorems.hex_ab.hex_36.Thm_Besicovitch_endpointStationarityDeterminant_ne_zero

set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Besicovitch
namespace Besicovitch
theorem _root_.solution :
    endpointBaseAngularCoefficient cStar certifiedEndpointPair.2 +
        endpointLambda * endpointLambdaAngularCoefficient certifiedEndpointPair.2 +
      endpointMu * endpointMuAngularCoefficient cStar certifiedEndpointPair.2 = 0 := by
  rw [endpointLambda, endpointMu, endpointCramerLambda, endpointCramerMu]
  field_simp [endpointStationarityDeterminant_ne_zero]
  rw [endpointStationarityDeterminant]
  ring
end Besicovitch
