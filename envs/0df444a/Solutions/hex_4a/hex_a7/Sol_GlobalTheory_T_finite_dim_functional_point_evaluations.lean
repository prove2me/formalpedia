-- Prove2me | solution 1 for GlobalTheory.T.finite_dim_functional_point_evaluations
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T01:31:23.014241+00:00
-- url     : https://prove2.me/submissions/ececf64e-d3fe-43ca-a578-962739f46e09

import Mathlib
import Definitions.hex_6c.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDimFunctionalPointEvaluations
import Mathlib
import Definitions.hex_d5.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDimFunctionalPointEvaluationsStatement
import Theorems.hex_83.hex_50.Thm_GlobalTheory_exists_eval_combination


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (Xt : Type) (S : Submodule ℂ (Xt → ℂ)) [FiniteDimensional ℂ S] (l : S →ₗ[ℂ] ℂ), ∃ (n : ℕ) (x : Fin n → Xt) (c : Fin n → ℂ), ∀ f : S, l f = ∑ i, c i * (f : Xt → ℂ) (x i) := by
  first | exact @GlobalTheory.exists_eval_combination | exact GlobalTheory.exists_eval_combination | (intros; apply GlobalTheory.exists_eval_combination <;> assumption)
end _root_.GlobalTheory.T
