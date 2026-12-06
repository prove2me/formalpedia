-- Prove2me | solution 2 for GlobalTheory.T.isUnitary_tAct_formT_of_isUnitary
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T00:53:28.15488+00:00
-- url     : https://prove2.me/submissions/0092806e-73f2-474a-8085-fd3886dacf16

import Mathlib
import Definitions.hex_c1.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUnitaryTAct
import Definitions.hex_0d.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrActApply
import Definitions.hex_bc.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUnitaryTActStatement
import Theorems.hex_6f.hex_ce.Thm_GlobalTheory_SteepMult_isUnitary_tAct


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg GlobalTheory.SteepMult
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (R S k : ℕ) (W : Type) [AddCommGroup W] [Module ℂ W] (actW : Mat R S →ₗ[ℂ] Module.End ℂ W)
    (B : W →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ), IsUnitary actW B → IsUnitary (tAct k actW) (formT k B) := by
  first | exact @GlobalTheory.SteepMult.isUnitary_tAct | exact GlobalTheory.SteepMult.isUnitary_tAct | (intros; apply GlobalTheory.SteepMult.isUnitary_tAct <;> assumption)
end _root_.GlobalTheory.T
