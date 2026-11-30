-- Prove2me | solution 1 for GlobalTheory.EtC.twSigma_line
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T19:15:05.165184+00:00
-- url     : https://prove2.me/submissions/67dee657-953e-47ea-a872-a37fbfe1b30c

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
namespace GlobalTheory.EtC
theorem _root_.solution (E : Spc) {N : ℕ} (V : E ⟶ ofCat (glCat N)) :
    twSigma E V ≫ PGL.line N = bidiag.map (twLine E V) ≫ (bidiagConst _).hom :=
  rfl
end GlobalTheory.EtC
