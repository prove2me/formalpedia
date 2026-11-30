-- Prove2me | solution 1 for GlobalTheory.FinGL.GGFree.tv_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T05:51:11.477068+00:00
-- url     : https://prove2.me/submissions/a4e41d45-b03e-4e17-b3b4-cb6bf932aab5

import Mathlib
import Definitions.hex_d4.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SplitDoublingNBlock
import Definitions.hex_81.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsColReduced
import Definitions.hex_75.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WhittakerSpaceDimFiniteGLLeOne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FinGL GlobalTheory.FinGL.GGFree
open GlobalTheory.FinGL Formalism.L2.DIV Module
variable {F : Type} [Field F] {r : ℕ}
namespace GlobalTheory.FinGL.GGFree
theorem _root_.solution (i j : Fin r) (h : i ≠ j) (x : F) :
    (tv i j h x : Matrix (Fin r) (Fin r) F) = 1 + Matrix.single i j x := rfl
end GlobalTheory.FinGL.GGFree
