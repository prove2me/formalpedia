-- Prove2me | solution 1 for GlobalTheory.JSW.Cut.eqv_cor_mul_col
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T05:30:04.267613+00:00
-- url     : https://prove2.me/submissions/85b3051d-2d4e-4a1b-9b58-380e4ccd567e

import Mathlib
import Definitions.hex_41.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemSupportComp
import Definitions.hex_1c.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteCharacterSumEqLocallyConstantOnCompaStatement
import Definitions.hex_57.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCompactCharAnnihilatorOfMemNhdsZero
import Definitions.hex_d5.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsClopenRowVectorOrbitCompactOpenGLStatement
import Definitions.hex_08.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqvCorMulCol
import Theorems.hex_49.hex_7a.Thm_GlobalTheory_JSW_KirFin_Eqv_apply_mir


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Topology GlobalTheory.SmGL GlobalTheory.Whittaker
open GlobalTheory GlobalTheory.JSW GlobalTheory.JSW.Cut
open GlobalTheory.JSW.KirFin
namespace GlobalTheory.JSW.Cut
theorem _root_.solution {F : Type} [NormedField F] {ψ : AddChar F ℂ} {m : ℕ} {W : GL (Fin (m + 2)) F → ℂ}
    (hW : Eqv ψ W) (h : GL (Fin (m + 1)) F) (x : Fin (m + 1) → F) :
    W (cor h * mir 1 x) = ψ (lr h ⬝ᵥ x) * W (cor h) := by
  change W (mir h 0 * mir 1 x) = _
  rw [mir_mul, hW.apply_mir, mul_one, add_zero]
  rfl
end GlobalTheory.JSW.Cut
