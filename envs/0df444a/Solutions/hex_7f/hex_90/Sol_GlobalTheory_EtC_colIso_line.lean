-- Prove2me | solution 1 for GlobalTheory.EtC.colIso_line
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T19:27:32.332917+00:00
-- url     : https://prove2.me/submissions/4db7d92b-a0a3-4293-8a8b-8d173551e684

import Mathlib
import Definitions.hex_bc.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BlockGLMap
import Definitions.hex_08.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpanRangeMulVecLe
import Theorems.hex_a6.hex_49.Thm_GlobalTheory_EtC_twIso_line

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
theorem _root_.solution (P : PSh) {N : ℕ} (V₀ : disc.obj P ⟶ ofCat (glCat N)) :
    (colIso P V₀).hom ≫ pullback.snd V₀ (PGL.pr N) ≫ PGL.line N = ptimes.snd P (Fib N) ≫ Fib.line N := by
  rw [colIso, Iso.trans_hom, Category.assoc, twIso_line]
  rfl
end GlobalTheory.EtC
