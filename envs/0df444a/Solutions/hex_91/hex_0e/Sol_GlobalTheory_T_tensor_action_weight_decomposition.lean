-- Prove2me | solution 1 for GlobalTheory.T.tensor_action_weight_decomposition
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:57:57.883821+00:00
-- url     : https://prove2.me/submissions/9db732e9-5ae1-4b9f-acb1-4961b1b2fc48

import Mathlib
import Definitions.hex_fe.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorActionWeightDecomposition
import Definitions.hex_0d.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrActApply
import Definitions.hex_7e.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorActionWeightDecompositionStatement
import Theorems.hex_74.hex_c4.Thm_GlobalTheory_SteepMult_tAct_mem_iSup_wtSub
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
    (∀ w, w ∈ ⨆ μ : Ix R S → ℚ, wtSub actW μ) →
    ∀ Ψ : (Fin k → NC R S) → W, Ψ ∈ ⨆ μ : Ix R S → ℚ, wtSub (tAct k actW) μ := by
  first | exact @GlobalTheory.SteepMult.tAct_mem_iSup_wtSub | exact GlobalTheory.SteepMult.tAct_mem_iSup_wtSub | (intros; apply GlobalTheory.SteepMult.tAct_mem_iSup_wtSub <;> assumption)
