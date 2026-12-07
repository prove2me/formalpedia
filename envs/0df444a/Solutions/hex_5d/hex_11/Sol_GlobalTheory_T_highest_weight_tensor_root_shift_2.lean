-- Prove2me | solution 2 for GlobalTheory.T.highest_weight_tensor_root_shift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:30:18.024491+00:00
-- url     : https://prove2.me/submissions/529fd78c-f073-44db-8b45-cc9f53797ba0

import Mathlib
import Definitions.hex_55.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HighestWeightTensorRootShift
import Definitions.hex_0d.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrActApply
import Definitions.hex_09.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HighestWeightTensorRootShiftStatement
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_1f.hex_bb.Thm_GlobalTheory_SteepMult_hw_tensor_one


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
theorem _root_.solution : ∀ (R S : ℕ) (W : Type) [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (actW : Mat R S →ₗ[ℂ] Module.End ℂ W) (Λ : Ix R S → ℚ) (v : W), IsKLieAct actW →
    (∀ w, w ∈ ⨆ μ : Ix R S → ℚ, wtSub actW μ) → IsHW actW Λ v → GlobalTheory.BlockReps.gen actW v = ⊤ →
    ∀ (ν : Ix R S → ℚ) (y : (Fin 1 → NC R S) → W), IsHW (tAct 1 actW) ν y →
      ∃ a b, ¬ sameBlock a b ∧ ν = GlobalTheory.RealLift.addRoot Λ a b := by
  first | exact @GlobalTheory.SteepMult.hw_tensor_one | exact GlobalTheory.SteepMult.hw_tensor_one | (intros; apply GlobalTheory.SteepMult.hw_tensor_one <;> assumption)
end _root_.GlobalTheory.T
