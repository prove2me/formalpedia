-- Prove2me | solution 1 for GlobalTheory.T.finrank_orderThreeRelation_add_twistedInvariant_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T16:31:20.81913+00:00
-- url     : https://prove2.me/submissions/9171cc51-ce0a-4dea-93b6-221014b5bea8

import Mathlib
import Definitions.hex_4d.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FinrankOrderThreeRelationAddTwistedInvariantLe
import Definitions.hex_cf.hex_04.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemTwInv
import Definitions.hex_98.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FinrankOrderThreeRelationAddTwistedInvariantLeStatement
import Theorems.hex_4f.hex_68.Thm_GlobalTheory_HeckeFamilyMatrices_CocBound_finrank_relThree_add_finrank_twInv_le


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
theorem _root_.solution : ∀ {G : Type} [Group G] {E : Type} [AddCommGroup E] [Module ℂ E] (Γ : Subgroup G) (ρ : G → E →ₗ[ℂ] E) (t : G), (∀ g h v, ρ (g * h) v = ρ h (ρ g v)) → (∀ v, ρ 1 v = v) → t ^ 6 = 1 → FiniteDimensional ℂ (twInv Γ (t ^ 3) (ρ (t ^ 3))) → FiniteDimensional ℂ (relThree Γ ρ t) ∧ Module.finrank ℂ (relThree Γ ρ t) + Module.finrank ℂ (twInv Γ t (ρ t)) ≤ Module.finrank ℂ (twInv Γ (t ^ 3) (ρ (t ^ 3))) := by
  first | exact @GlobalTheory.HeckeFamilyMatrices.CocBound.finrank_relThree_add_finrank_twInv_le | exact GlobalTheory.HeckeFamilyMatrices.CocBound.finrank_relThree_add_finrank_twInv_le | (intros; apply GlobalTheory.HeckeFamilyMatrices.CocBound.finrank_relThree_add_finrank_twInv_le <;> assumption)
end _root_.GlobalTheory.T
