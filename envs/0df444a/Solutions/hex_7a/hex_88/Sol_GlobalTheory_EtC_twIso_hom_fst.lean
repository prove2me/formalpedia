-- Prove2me | solution 1 for GlobalTheory.EtC.twIso_hom_fst
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T19:15:40.05255+00:00
-- url     : https://prove2.me/submissions/08bc7e25-c1a9-45cb-a8eb-cbbfc648b089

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
    (twIso E V).hom ≫ pullback.fst V (PGL.pr N) = twPi E V :=
  (twIsLimit E V).conePointUniqueUpToIso_hom_comp (pullbackIsPullback V (PGL.pr N)) WalkingCospan.left
end GlobalTheory.EtC
