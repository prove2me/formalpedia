-- Prove2me | solution 2 for Reformulated.AutPerF.AlgCl.norm_eq_spectralNorm
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T23:31:03.569512+00:00
-- url     : https://prove2.me/submissions/d2d36838-2bdf-4553-b174-6ba2a0064a57

import Mathlib
import Definitions.hex_89.hex_85.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_UniformContinuousConstSMulOfIsIsometricSMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Ideal Filter Topology
open Reformulated Reformulated.AutPerF
universe u v
variable (K : Type u) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
open Reformulated.AutPerF.AlgCl
theorem solution (x : AlgCl K) : ‖x‖ = spectralNorm K (AlgCl K) x := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
