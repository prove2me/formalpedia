-- Prove2me | solution 1 for GlobalTheory.EtC.twIso_hom_snd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T19:15:02.301423+00:00
-- url     : https://prove2.me/submissions/7a78c4b7-4cfc-4a0e-956c-25add54485f5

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
    (twIso E V).hom ≫ pullback.snd V (PGL.pr N) = twSigma E V :=
  (twIsLimit E V).conePointUniqueUpToIso_hom_comp (pullbackIsPullback V (PGL.pr N)) WalkingCospan.right
end GlobalTheory.EtC
