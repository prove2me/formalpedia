-- Prove2me | solution 1 for GlobalTheory.T.reduced_finite_free_points_separate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T02:20:38.575057+00:00
-- url     : https://prove2.me/submissions/5a80b0b9-50c5-41a9-bf0c-649304a71159

import Mathlib
import Definitions.hex_2b.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReducedFiniteFreePointsSeparate
import Mathlib
import Definitions.hex_ec.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReducedFiniteFreePointsSeparateStatement
import Theorems.hex_37.hex_27.Thm_GlobalTheory_finite_free_reduced_points_finite_and_separate


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open scoped TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (R K : Type) [CommRing R] [IsDomain R] [Field K] [IsAlgClosed K] [Algebra R K] [IsFractionRing R K] (r : R), r ≠ 0 →
    ∀ (C : Type) [CommRing C] [Algebra R C] [Algebra (Localization.Away r) C] [IsScalarTower R (Localization.Away r) C]
      [Module.Finite (Localization.Away r) C] [Module.Free (Localization.Away r) C], IsReduced C →
      Finite (C →ₐ[R] K) ∧ ∀ a : C, (∀ ψ : C →ₐ[R] K, ψ a = 0) → a = 0 := by
  first | exact @GlobalTheory.finite_free_reduced_points_finite_and_separate | exact GlobalTheory.finite_free_reduced_points_finite_and_separate | (intros; apply GlobalTheory.finite_free_reduced_points_finite_and_separate <;> assumption)
end _root_.GlobalTheory.T
