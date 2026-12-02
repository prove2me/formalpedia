-- Prove2me | solution 1 for Besicovitch.endpoint_weight_reduction_margin
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T11:25:31.220041+00:00
-- url     : https://prove2.me/submissions/b3bafc18-90fd-40c2-8c02-53512221d082

module
public import Definitions.hex_eb.hex_ff.Def_Besicovitch_Certificates_EndpointBridge
public import Definitions.hex_3f.hex_18.Def_Besicovitch_Certificates_RadicalInterval
public import Definitions.hex_ea.hex_93.Def_Besicovitch_SixPoint_WeightedReduction
public import Definitions.hex_e3.hex_6b.Def_Besicovitch_SixPoint_EndpointWeights
public import Theorems.hex_d5.hex_48.Thm_Besicovitch_one_lt_endpoint_weight_penalty_margin

set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Besicovitch
namespace Besicovitch
theorem _root_.solution :
    2 + endpointMu ≤ weightedSecondPenalty cStar endpointLambda endpointMu := by
  linarith [one_lt_endpoint_weight_penalty_margin]
end Besicovitch
