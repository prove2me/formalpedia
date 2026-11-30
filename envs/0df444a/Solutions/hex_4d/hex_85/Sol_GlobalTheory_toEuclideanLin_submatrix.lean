-- Prove2me | solution 1 for GlobalTheory.toEuclideanLin_submatrix
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T13:34:42.538859+00:00
-- url     : https://prove2.me/submissions/86abef17-32f1-4735-852c-139fb4a2e8bc

import Mathlib
import Definitions.hex_11.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SingularValuesSubmatrix

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open Module
namespace GlobalTheory
theorem _root_.solution (p q : ℕ) (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (α : ι ≃ Fin p) (β : κ ≃ Fin q) (B : Matrix (Fin p) (Fin q) ℂ) :
    (Matrix.toEuclideanLin (B.submatrix α β) : EuclideanSpace ℂ κ →ₗ[ℂ] EuclideanSpace ℂ ι) =
      (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ α.symm).toLinearEquiv.toLinearMap ∘ₗ
        (Matrix.toEuclideanLin B : EuclideanSpace ℂ (Fin q) →ₗ[ℂ] EuclideanSpace ℂ (Fin p)) ∘ₗ
        (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ β).toLinearEquiv.toLinearMap := by
  ext x i
  simp [Matrix.toEuclideanLin, LinearIsometryEquiv.piLpCongrLeft_apply, Matrix.mulVec, dotProduct]
end GlobalTheory
