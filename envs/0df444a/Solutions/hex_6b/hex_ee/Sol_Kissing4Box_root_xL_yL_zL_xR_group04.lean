-- Prove2me | solution 1 for Kissing4Box_root_xL_yL_zL_xR.group04
-- status  : ACCEPTED   (prove)
-- author  : @studer
-- created : 2026-12-11T21:25:41.166881+00:00
-- url     : https://prove2.me/submissions/ca040e3d-ffbd-4c00-8ffa-7c879ce74013

import Definitions.hex_4c.hex_99.Def_Kissing4_root_xL_yL_zL_xR

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

open Bernstein FourDimCert FourDimBranch_root_xL_yL_zL_xR FourDimBranch_root_xL_yL_zL_xR.Checkpoint FourDimBranch_root_xL_yL_zL_xR.CheckCore

theorem solution :
  ((bisectPair rootPolyDegree poly_root1s1 .x).1 = poly_root1s1s0) ∧
  (checkIntegerTree rootPolyDegree rootGramDegree (bisectPair rootPolyDegree poly_root1s1s0 .y).1 (bisectPair rootGramDegree (bisectPair rootGramDegree (bisectPair rootGramDegree (bisectPair rootGramDegree (FastOuterSupport.toPlanes gram) .y).2 .z).2 .x).1 .y).1 t_root1s1s0s0 = true) ∧
  ((bisectPair rootPolyDegree poly_root1s1s0 .y).2 = poly_root1s1s0s1) ∧
  (checkIntegerTree rootPolyDegree rootGramDegree (bisectPair rootPolyDegree poly_root1s1s0s1 .z).1 (bisectPair rootGramDegree (bisectPair rootGramDegree (bisectPair rootGramDegree (bisectPair rootGramDegree (bisectPair rootGramDegree (FastOuterSupport.toPlanes gram) .y).2 .z).2 .x).1 .y).2 .z).1 t_root1s1s0s1s0 = true) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

#print axioms solution
