-- Prove2me | solution 1 for GlobalTheory.T.dual_points_generic_finite
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T01:22:29.468232+00:00
-- url     : https://prove2.me/submissions/f426fe08-4cd3-42cb-867c-7f08b6b6b401

import Mathlib
import Definitions.hex_1e.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualPointsGenericFinite
import Mathlib
import Definitions.hex_ce.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualPointsGenericFiniteStatement
import Theorems.hex_18.hex_c3.Thm_GlobalTheory_isReduced_of_dualNumber_points_trivial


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
theorem _root_.solution : ∀ (R K : Type) [CommRing R] [IsDomain R] [Field K] [CharZero K] [Algebra R K] [IsFractionRing R K] (r : R), r ≠ 0 →
    ∀ (C : Type) [CommRing C] [Algebra R C] [Algebra (Localization.Away r) C] [IsScalarTower R (Localization.Away r) C]
      [Module.Finite (Localization.Away r) C] [Module.Free (Localization.Away r) C],
      (∀ (k : Type) [Field k] [Algebra R k] [Algebra K k] [IsScalarTower R K k] (ψ : C →ₐ[R] DualNumber k),
        ψ = ((TrivSqZeroExt.inlAlgHom R k k).comp (TrivSqZeroExt.fstHom R k k)).comp ψ) → IsReduced C := by
  first | exact @GlobalTheory.isReduced_of_dualNumber_points_trivial | exact GlobalTheory.isReduced_of_dualNumber_points_trivial | (intros; apply GlobalTheory.isReduced_of_dualNumber_points_trivial <;> assumption)
end _root_.GlobalTheory.T
