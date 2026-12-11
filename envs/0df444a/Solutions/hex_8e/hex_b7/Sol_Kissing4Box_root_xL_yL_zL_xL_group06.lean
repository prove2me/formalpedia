-- Prove2me | solution 1 for Kissing4Box_root_xL_yL_zL_xL.group06
-- status  : ACCEPTED   (prove)
-- author  : @studer
-- created : 2026-12-11T21:25:42.188828+00:00
-- url     : https://prove2.me/submissions/16fc7bb6-68b2-40de-952e-1e8c976f852f

import Definitions.hex_14.hex_15.Def_Kissing4_root_xL_yL_zL_xL

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

open Bernstein FourDimCert FourDimBranch_root_xL_yL_zL_xL FourDimBranch_root_xL_yL_zL_xL.Checkpoint FourDimBranch_root_xL_yL_zL_xL.CheckCore

theorem solution :
  ((bisectPair rootPolyDegree poly_root1s1s1s1s1s1 .x).1 = poly_root1s1s1s1s1s1s0) ∧
  ((bisectPair rootGramDegree gram_root1s1s1s1s1s1 .x).1 = gram_root1s1s1s1s1s1s0) ∧
  (checkIntegerTree rootPolyDegree rootGramDegree (bisectPair rootPolyDegree poly_root1s1s1s1s1s1s0 .x).1 (bisectPair rootGramDegree gram_root1s1s1s1s1s1s0 .x).1 t_root1s1s1s1s1s1s0s0 = true) ∧
  (checkIntegerTree rootPolyDegree rootGramDegree (bisectPair rootPolyDegree poly_root1s1s1s1s1s1s0 .x).2 (bisectPair rootGramDegree gram_root1s1s1s1s1s1s0 .x).2 t_root1s1s1s1s1s1s0s1 = true) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

#print axioms solution
