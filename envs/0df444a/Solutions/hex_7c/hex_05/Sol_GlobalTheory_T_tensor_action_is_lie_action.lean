-- Prove2me | solution 1 for GlobalTheory.T.tensor_action_is_lie_action
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:51:06.311532+00:00
-- url     : https://prove2.me/submissions/dfc6b585-d61b-4404-b1e5-6d59b0b81caf

import Mathlib
import Definitions.hex_6c.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorActionIsLieAction
import Definitions.hex_0d.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrActApply
import Definitions.hex_b1.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorActionIsLieActionStatement
import Theorems.hex_08.hex_e0.Thm_GlobalTheory_SteepMult_TLie_isKLieAct_tAct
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
theorem solution : ∀ (R S k : ℕ) (W : Type) [AddCommGroup W] [Module ℂ W] (actW : Mat R S →ₗ[ℂ] Module.End ℂ W),
    IsKLieAct actW → IsKLieAct (tAct k actW) := by
  first | exact @GlobalTheory.SteepMult.TLie.isKLieAct_tAct | exact GlobalTheory.SteepMult.TLie.isKLieAct_tAct | (intros; apply GlobalTheory.SteepMult.TLie.isKLieAct_tAct <;> assumption)
