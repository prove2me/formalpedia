-- Prove2me | solution 3 for CollatzEndpointTransport.FixedTotal.lengthPowSum_one
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:39:03.098271+00:00
-- url     : https://prove2.me/submissions/5c1326b7-7cad-452e-a5e5-b860adf321bf

import Definitions.hex_0d.hex_98.Def_CollatzEndpointTransport_Linear_FixedTotalCompositionRecurrence
import Definitions.hex_1f.hex_e3.Def_CollatzEndpointTransport_Linear_FixedTotalFirstMoment
set_option autoImplicit false
open CollatzEndpointTransport
open CollatzEndpointTransport.FixedTotal
open Nat Finset
noncomputable section
theorem solution :
    lengthPowSum 1 = 3 := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold lengthPowSum; first | rfl | simp_all | ring | omega | grind | aesop)
