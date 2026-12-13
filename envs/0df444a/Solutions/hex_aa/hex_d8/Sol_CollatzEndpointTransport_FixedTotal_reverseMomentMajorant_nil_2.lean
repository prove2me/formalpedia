-- Prove2me | solution 2 for CollatzEndpointTransport.FixedTotal.reverseMomentMajorant_nil
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:24:02.259654+00:00
-- url     : https://prove2.me/submissions/1dc907f1-2a2b-4e6d-bc10-54d35b482685

import Definitions.hex_9e.hex_ba.Def_CollatzEndpointTransport_Linear_CentralRenyiCore
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecificLimits.Normed
import Definitions.hex_0d.hex_16.Def_CollatzEndpointTransport_Linear_CentralRenyiReverse
set_option autoImplicit false
open CollatzEndpointTransport
open CollatzEndpointTransport.FixedTotal
open Nat
open Finset
open scoped NNReal
noncomputable section
theorem solution (theta : ℝ) :
    reverseMomentMajorant theta [] = 1 := by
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
  | (try unfold reverseMomentMajorant; try unfold theta; first | rfl | simp_all | ring | omega | grind | aesop)
