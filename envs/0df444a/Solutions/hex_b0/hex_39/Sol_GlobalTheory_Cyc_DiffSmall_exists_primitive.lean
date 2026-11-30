-- Prove2me | solution 1 for GlobalTheory.Cyc.DiffSmall.exists_primitive
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-25T14:42:29.36449+00:00
-- url     : https://prove2.me/submissions/e9783c64-2463-4398-abe3-769cc8c32ecd

import Mathlib
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_4c.hex_56.Def_Formalism_LocalToGlobal_ProjectiveLattices_AvMono
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_96.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsDiscreteValuationRingIntegralClosurePadicInt
import Definitions.hex_0c.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsCycCycChar
import Definitions.hex_29.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicCharacterPadicBasicProperties
import Definitions.hex_68.hex_13.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinrankCyclotomicExtAndCyclotomicCharSurjectiveStatement
import Definitions.hex_f7.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegersEqSumZetaPowStatement
import Definitions.hex_a8.hex_96.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsTraceNormGe
import Theorems.hex_a7.hex_c3.Thm_GlobalTheory_Cyc_DiffSmall_exists_generator
import Theorems.hex_39.hex_83.Thm_GlobalTheory_Cyc_DiffSmall_gal_aeval

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.Cyc Polynomial
noncomputable section
open GlobalTheory GlobalTheory.Cyc
open GlobalTheory.Cyc.DiffSmall
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.Cyc.DiffSmall
theorem _root_.solution (L : FinExt l) : ∃ y ∈ L.1, ‖y‖ ≤ 1 ∧
    ∀ g : GQ l, g y = y → g ∈ L.1.fixingSubgroup := by
  haveI := L.2
  obtain ⟨x, hxL, hx, hgen⟩ := exists_generator L.1
  refine ⟨x, hxL, hx, fun g hg => (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun z hz => ?_⟩
  have h1 : ∀ z ∈ L.1, ‖z‖ ≤ 1 → g z = z := fun z hz hn => by
    obtain ⟨p, rfl⟩ := hgen z hz hn
    rw [gal_aeval, hg]
  by_cases hn : ‖z‖ ≤ 1
  · exact h1 z hz hn
  · have := h1 z⁻¹ (inv_mem hz) (by rw [norm_inv]; exact inv_le_one_of_one_le₀ (not_le.1 hn).le)
    rwa [map_inv₀, inv_inj] at this
end GlobalTheory.Cyc.DiffSmall
