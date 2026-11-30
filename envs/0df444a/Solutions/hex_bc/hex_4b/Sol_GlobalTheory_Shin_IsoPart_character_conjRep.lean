-- Prove2me | solution 1 for GlobalTheory.Shin.IsoPart.character_conjRep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T12:05:41.477088+00:00
-- url     : https://prove2.me/submissions/e633fb96-29b6-46c8-b368-6d6bb80d7877

import Mathlib
import Definitions.hex_02.hex_54.Def_Development_AbelianVarietyTheory_Definitions_CommutativeAlgebra_AbByPOfComm
import Definitions.hex_6f.hex_46.Def_Development_AbelianVarietyTheory_Definitions_CommutativeAlgebra_InvariantSubspaceMobiusInverseRecEqOfFinrankLt
import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Shin
open Polynomial GlobalTheory.CuspGL
open scoped Classical
open GlobalTheory.Shin.IsoPart
namespace GlobalTheory.Shin.IsoPart
theorem _root_.solution {G : Type} [Group G] {n : ℕ} (σ : Representation ℂ G (Fin n → ℂ)) (g : G) :
    (conjRep σ).character g = star (σ.character g) := by
  have h : ∀ A : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ), LinearMap.trace ℂ _ A = (LinearMap.toMatrix' A).trace := fun A => by
    rw [LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ (Fin n)), LinearMap.toMatrix_eq_toMatrix']
  unfold Representation.character
  rw [h, h]
  simp [conjRep, Matrix.trace]
end GlobalTheory.Shin.IsoPart
