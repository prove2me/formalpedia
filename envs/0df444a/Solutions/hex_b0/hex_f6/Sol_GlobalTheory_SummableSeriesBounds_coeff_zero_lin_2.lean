-- Prove2me | solution 2 for GlobalTheory.SummableSeriesBounds.coeff_zero_lin
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:39:24.130307+00:00
-- url     : https://prove2.me/submissions/cb33e448-dfa6-4c98-b7e3-7a2e054d6f8f

import Mathlib
import Definitions.hex_13.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SummableNormMulPowOfBounded
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.SummableSeriesBounds
open PowerSeries Filter Topology
variable {C : Type} [NontriviallyNormedField C] [IsUltrametricDist C]
omit [IsUltrametricDist C]
theorem solution (π : C) (G : PowerSeries C) :
    coeff 0 ((X - PowerSeries.C π) * G) = -(π * coeff 0 G) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
