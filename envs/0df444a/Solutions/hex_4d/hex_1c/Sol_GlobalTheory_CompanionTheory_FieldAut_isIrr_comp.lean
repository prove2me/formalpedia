-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FieldAut.isIrr_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T05:45:51.474234+00:00
-- url     : https://prove2.me/submissions/5d4b4981-987c-4285-a39e-2612b748d6fd

import Mathlib
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_1e.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LabelDatum
import Definitions.hex_e7.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ComplexFieldAutActsHarishChandraCharacters
import Theorems.hex_3e.hex_e9.Thm_GlobalTheory_CompanionTheory_FieldAut_trace_galRep

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.GLq Formalism.MainNotions.ArithmeticCylinders Polynomial
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FieldAut
variable {G : Type} [Group G]
variable [Fintype G]
namespace GlobalTheory.CompanionTheory.FieldAut
theorem _root_.solution (σ : ℂ ≃+* ℂ) {χ : G → ℂ} (h : IsIrr χ) : IsIrr (σ ∘ χ) := by
  obtain ⟨V, hs, hV⟩ := h
  have hW : ∀ x, (FDRep.of (galRep σ V)).character x = σ (V.character x) := fun x => trace_galRep σ V x
  refine ⟨FDRep.of (galRep σ V), ?_, fun x => by rw [hW, hV]; rfl⟩
  rw [FDRep.simple_iff_char_is_norm_one]
  have h := congrArg σ ((FDRep.simple_iff_char_is_norm_one V).1 hs)
  rw [map_natCast, map_sum] at h
  rw [← h]
  exact Finset.sum_congr rfl fun x _ => by rw [map_mul, hW, hW]
end GlobalTheory.CompanionTheory.FieldAut
