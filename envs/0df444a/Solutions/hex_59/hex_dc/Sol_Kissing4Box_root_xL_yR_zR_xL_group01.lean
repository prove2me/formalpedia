-- Prove2me | solution 1 for Kissing4Box_root_xL_yR_zR_xL.group01
-- status  : ACCEPTED   (prove)
-- author  : @studer
-- created : 2026-12-11T21:26:03.85085+00:00
-- url     : https://prove2.me/submissions/a6b957f6-40da-43ee-ad8b-4647fbdff7d9

import Definitions.hex_1d.hex_cb.Def_Kissing4_root_xL_yR_zR_xL

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

open Bernstein FourDimCert FourDimBranch_root_xL_yR_zR_xL FourDimBranch_root_xL_yR_zR_xL.Checkpoint FourDimBranch_root_xL_yR_zR_xL.CheckCore

theorem solution :
  ((bisectPair rootPolyDegree (FastOuterSupport.toPlanes poly) .y).1 = poly_root0) ∧
  ((bisectPair rootPolyDegree poly_root0 .z).1 = poly_root0s0) ∧
  ((bisectPair rootPolyDegree poly_root0s0 .y).1 = poly_root0s0s0) ∧
  (checkIntegerTree rootPolyDegree rootGramDegree (bisectPair rootPolyDegree poly_root0s0s0 .z).1 (bisectPair rootGramDegree (bisectPair rootGramDegree (bisectPair rootGramDegree (bisectPair rootGramDegree (FastOuterSupport.toPlanes gram) .y).1 .z).1 .y).1 .z).1 t_root0s0s0s0 = true) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

#print axioms solution
