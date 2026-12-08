-- Prove2me | solution 3 for GlobalTheory.EtC.twSigma_line
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:34:44.997138+00:00
-- url     : https://prove2.me/submissions/7b52c85c-12c2-4996-9930-892229e25f03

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
  | (try unfold twSigma; try unfold PGL.line; try unfold bidiag.map; first | rfl | omega | ring | norm_num | simp_all | grind)
