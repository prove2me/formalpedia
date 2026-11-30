-- Prove2me | solution 1 for GlobalTheory.EtC.twIso_line
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T19:19:45.510131+00:00
-- url     : https://prove2.me/submissions/542d1fbb-ebed-473f-8524-6b46910f65db

import Mathlib
import Definitions.hex_bc.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BlockGLMap
import Definitions.hex_08.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpanRangeMulVecLe
import Theorems.hex_4c.hex_c9.Thm_GlobalTheory_EtC_twSigma_line
import Theorems.hex_6a.hex_b6.Thm_GlobalTheory_EtC_twIso_hom_snd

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
    (twIso E V).hom ≫ pullback.snd V (PGL.pr N) ≫ PGL.line N = bidiag.map (twLine E V) ≫ (bidiagConst _).hom := by
  rw [← Category.assoc, twIso_hom_snd]
  exact twSigma_line E V
end GlobalTheory.EtC
