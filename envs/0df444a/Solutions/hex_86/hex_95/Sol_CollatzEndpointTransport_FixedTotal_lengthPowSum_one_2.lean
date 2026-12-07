-- Prove2me | solution 2 for CollatzEndpointTransport.FixedTotal.lengthPowSum_one
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:51:13.701986+00:00
-- url     : https://prove2.me/submissions/eab1934f-fa12-4439-823c-f9e482aaba0c

import Definitions.hex_0d.hex_98.Def_CollatzEndpointTransport_Linear_FixedTotalCompositionRecurrence
import Definitions.hex_1f.hex_e3.Def_CollatzEndpointTransport_Linear_FixedTotalFirstMoment
set_option autoImplicit false
open CollatzEndpointTransport
open CollatzEndpointTransport.FixedTotal
open Nat Finset
noncomputable section
theorem solution :
    lengthPowSum 1 = 3 := by 
  first | rfl | exact map_zero _ | exact map_one _ | exact map_add _ _ _ | exact map_sub _ _ _ | exact map_neg _ _ | exact map_mul _ _ _ | exact map_smul _ _ _ | exact map_inv₀ _ _ | simp
