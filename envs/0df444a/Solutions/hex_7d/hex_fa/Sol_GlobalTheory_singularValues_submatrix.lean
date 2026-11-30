-- Prove2me | solution 1 for GlobalTheory.singularValues_submatrix
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T17:08:02.127844+00:00
-- url     : https://prove2.me/submissions/fab80302-df74-4ed3-8dfe-1b20f84a6d16

import Mathlib
import Definitions.hex_11.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SingularValuesSubmatrix
import Theorems.hex_a6.hex_eb.Thm_GlobalTheory_singularValues_linearIsometryEquiv_comp
import Theorems.hex_4d.hex_85.Thm_GlobalTheory_toEuclideanLin_submatrix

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
theorem _root_.solution : ∀ (p q : ℕ) (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (α : ι ≃ Fin p) (β : κ ≃ Fin q) (B : Matrix (Fin p) (Fin q) ℂ), (Matrix.toEuclideanLin (B.submatrix α β) : EuclideanSpace ℂ κ →ₗ[ℂ] EuclideanSpace ℂ ι).singularValues = (Matrix.toEuclideanLin B : EuclideanSpace ℂ (Fin q) →ₗ[ℂ] EuclideanSpace ℂ (Fin p)).singularValues := by
  intro p q ι κ _ _ _ _ α β B
  rw [toEuclideanLin_submatrix]
  exact singularValues_linearIsometryEquiv_comp _ _ _
end GlobalTheory
