-- Prove2me | solution 1 for GlobalTheory.T.tensor_points_separate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T02:21:03.109987+00:00
-- url     : https://prove2.me/submissions/093d86d5-2355-4909-97d2-d479bd817930

import Mathlib
import Definitions.hex_f3.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorPointsSeparate
import Mathlib
import Definitions.hex_35.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorPointsSeparateStatement
import Theorems.hex_5e.hex_77.Thm_GlobalTheory_tensor_eq_zero_of_points_separate


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open scoped TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (R K : Type) [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K] (C C' : Type) [CommRing C] [Algebra R C] [CommRing C'] [Algebra R C'] [Module.Flat R C'], Finite (C →ₐ[R] K) → (∀ a : C, (∀ ψ : C →ₐ[R] K, ψ a = 0) → a = 0) → (∀ a : C', (∀ ψ : C' →ₐ[R] K, ψ a = 0) → a = 0) → ∀ d : C ⊗[R] C', (∀ Ψ : C ⊗[R] C' →ₐ[R] K, Ψ d = 0) → d = 0 := by
  first | exact @GlobalTheory.tensor_eq_zero_of_points_separate | exact GlobalTheory.tensor_eq_zero_of_points_separate | (intros; apply GlobalTheory.tensor_eq_zero_of_points_separate <;> assumption)
end _root_.GlobalTheory.T
