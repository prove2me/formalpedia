-- Prove2me | solution 2 for CollatzEndpointTransport.FixedTotal.reverseMomentTerm_cons_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T04:47:16.638231+00:00
-- url     : https://prove2.me/submissions/1e708d3a-d813-4655-8517-3b0e807b42e6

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
set_option maxHeartbeats 120000
theorem solution
    (theta : ℝ) (k : ℕ) (ks : List ℕ) :
    reverseMomentTerm theta (k :: ks) 0 =
      1 / (((2 : ℝ≥0) ^ k) ^ theta) := by
  try intros
  first | rfl | trivial | simp | (ext; simp) | omega | norm_num | simp_all
