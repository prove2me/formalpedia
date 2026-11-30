-- Prove2me | solution 1 for GlobalTheory.T.finrank_twistedLeftInvariant_mul_of_free_action
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T16:42:27.397074+00:00
-- url     : https://prove2.me/submissions/f947c96f-3753-4339-8d69-4f39ef78fa46

import Mathlib
import Definitions.hex_ea.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FinrankTwistedLeftInvariantMulOfFreeAction
import Definitions.hex_cf.hex_04.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemTwInv
import Definitions.hex_56.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FinrankTwistedLeftInvariantMulOfFreeActionStatement
import Theorems.hex_f9.hex_25.Thm_GlobalTheory_HeckeFamilyMatrices_CocBound_finrank_twInv_mul_of_free


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.HeckeFamilyMatrices.CocBound
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {G : Type} [Group G] {E : Type} [AddCommGroup E] [Module ℂ E] (Γ : Subgroup G) (g : G) (A : E →ₗ[ℂ] E) (m : ℕ), Γ.FiniteIndex → FiniteDimensional ℂ E → 0 < m → g ^ m = 1 → A ^ m = 1 → (∀ (x : G) (k : ℕ), 0 < k → k < m → x * g ^ k * x⁻¹ ∉ Γ) → FiniteDimensional ℂ (twInv Γ g A) ∧ Module.finrank ℂ (twInv Γ g A) * m = Γ.index * Module.finrank ℂ E := by
  first | exact @GlobalTheory.HeckeFamilyMatrices.CocBound.finrank_twInv_mul_of_free | exact GlobalTheory.HeckeFamilyMatrices.CocBound.finrank_twInv_mul_of_free | (intros; apply GlobalTheory.HeckeFamilyMatrices.CocBound.finrank_twInv_mul_of_free <;> assumption)
end _root_.GlobalTheory.T
