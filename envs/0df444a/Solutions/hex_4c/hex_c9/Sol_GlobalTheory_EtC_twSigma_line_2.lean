-- Prove2me | solution 2 for GlobalTheory.EtC.twSigma_line
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:30:47.193483+00:00
-- url     : https://prove2.me/submissions/42653981-830e-43c7-9bf2-d7a9222b502c

import Mathlib
import Definitions.hex_bc.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BlockGLMap
import Definitions.hex_08.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpanRangeMulVecLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite
open GlobalTheory GlobalTheory.EtC
theorem solution (E : Spc) {N : ℕ} (V : E ⟶ ofCat (glCat N)) :
    twSigma E V ≫ PGL.line N = bidiag.map (twLine E V) ≫ (bidiagConst _).hom := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
