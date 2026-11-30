-- Prove2me | solution 1 for GlobalTheory.T.lu_decomposition_unitriangular_unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T01:37:54.601847+00:00
-- url     : https://prove2.me/submissions/65add14f-a359-42fd-b363-91c36c3e1d92

import Mathlib
import Definitions.hex_62.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LuDecompositionUnitriangularUnique
import Mathlib
import Definitions.hex_89.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LuDecompositionUnitriangularUniqueStatement
import Theorems.hex_78.hex_bb.Thm_GlobalTheory_lu_unique


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (R : Type) [CommRing R] (m : ℕ) (A₁ A₂ N₁ U N₀ : Matrix (Fin m) (Fin m) R), (∀ i j, i < j → A₁ i j = 0) → (∀ i j, i < j → A₂ i j = 0) → (∀ i j, j < i → N₁ i j = 0) → (∀ i, N₁ i i = 1) → (∀ i j, j < i → U i j = 0) → (∀ i, U i i = 1) → (∀ i j, j < i → N₀ i j = 0) → (∀ i, N₀ i i = 1) → A₁ * A₂ * N₁ = U * N₀ → N₁ = U * N₀ := by
  first | exact @GlobalTheory.lu_unique | exact GlobalTheory.lu_unique | (intros; apply GlobalTheory.lu_unique <;> assumption)
end _root_.GlobalTheory.T
