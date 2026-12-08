-- Prove2me | solution 3 for CollatzEndpointTransport.FixedTotal.prependOne_length
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:32:10.741585+00:00
-- url     : https://prove2.me/submissions/57da0a42-4249-4054-bd57-b78e21dff8a8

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
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold prependOne; try unfold length; try unfold c.length; first | rfl | omega | ring | norm_num | simp_all | grind)
