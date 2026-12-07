-- Prove2me | solution 2 for CollatzEndpointTransport.FixedTotal.prependOne_length
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:59:43.648942+00:00
-- url     : https://prove2.me/submissions/bfffb48e-fd4e-4fc9-87d2-a707863afc67

import Definitions.hex_13.hex_b0.Def_CollatzEndpointTransport_Linear_FixedTotalComposition
import Definitions.hex_0d.hex_98.Def_CollatzEndpointTransport_Linear_FixedTotalCompositionRecurrence
set_option autoImplicit false
open CollatzEndpointTransport
open CollatzEndpointTransport.FixedTotal
open Nat Finset
noncomputable section
theorem solution
    {N : ℕ} (c : Composition N) :
    (prependOne c).length = c.length + 1 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
