-- Prove2me | solution 1 for GlobalTheory.T.finrank_cocycleExtension_le_orderThreeRelation_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T16:57:24.166489+00:00
-- url     : https://prove2.me/submissions/b75b83b0-2d58-4824-a56e-c35d9fb2795f

import Mathlib
import Definitions.hex_7d.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FinrankCocycleExtensionLeOrderThreeRelationAdd
import Definitions.hex_cf.hex_04.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemTwInv
import Definitions.hex_86.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FinrankCocycleExtensionLeOrderThreeRelationAddStatement
import Theorems.hex_6b.hex_a3.Thm_GlobalTheory_HeckeFamilyMatrices_CocBound_finrank_extn_le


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
theorem _root_.solution : ∀ {G : Type} [Group G] {E : Type} [AddCommGroup E] [Module ℂ E] (Γ : Subgroup G) (ρ : G → E →ₗ[ℂ] E) (s t : G), (∀ g h v, ρ (g * h) v = ρ h (ρ g v)) → (∀ v, ρ 1 v = v) → s ^ 2 = t ^ 3 → Subgroup.closure ({s, t} : Set G) = ⊤ → FiniteDimensional ℂ E → FiniteDimensional ℂ (relThree Γ ρ t) → FiniteDimensional ℂ (extn Γ ρ s) ∧ Module.finrank ℂ (extn Γ ρ s) ≤ Module.finrank ℂ (relThree Γ ρ t) + Module.finrank ℂ E := by
  first | exact @GlobalTheory.HeckeFamilyMatrices.CocBound.finrank_extn_le | exact GlobalTheory.HeckeFamilyMatrices.CocBound.finrank_extn_le | (intros; apply GlobalTheory.HeckeFamilyMatrices.CocBound.finrank_extn_le <;> assumption)
end _root_.GlobalTheory.T
