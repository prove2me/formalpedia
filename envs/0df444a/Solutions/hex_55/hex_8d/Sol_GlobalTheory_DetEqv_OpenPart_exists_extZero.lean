-- Prove2me | solution 1 for GlobalTheory.DetEqv.OpenPart.exists_extZero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:41:15.375543+00:00
-- url     : https://prove2.me/submissions/2b9cf2e6-02e4-4b04-8243-aa950dc2d135

import Mathlib
import Definitions.hex_7d.hex_35.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MatrixMeasurableSpace
import Definitions.hex_50.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsSubquotientDetRepParInd
import Definitions.hex_4e.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VanishAt
import Definitions.hex_ac.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FibreSBEventuallySliceEq
import Definitions.hex_27.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapEqZeroOfFiberIntegral
import Definitions.hex_2b.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LinearChangeOfVariablesLocalFieldMatrix
import Definitions.hex_3b.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitWeilEquivariantFunctionalUnique
import Theorems.hex_05.hex_14.Thm_GlobalTheory_DetEqv_OpenPart_extZero_apply
import Theorems.hex_5b.hex_74.Thm_GlobalTheory_DetEqv_OpenPart_extZero_apply_off
import Theorems.hex_b5.hex_96.Thm_GlobalTheory_SplitWeil_HasConductor_continuous


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.DetEqv GlobalTheory.DetEqv.OpenPart
open Set Filter Topology Matrix MeasureTheory GlobalTheory.SplitWeil ValuativeRel
variable {W X T : Type} [TopologicalSpace W] [TopologicalSpace X] [TopologicalSpace T] [T2Space T]
namespace GlobalTheory.DetEqv.OpenPart
theorem _root_.solution {ι : W → X} (hι : IsOpenEmbedding ι) {π : X → T} (hπ : Continuous π) (t₀ : T)
    (hr : ∀ x, x ∈ range ι ↔ π x ≠ t₀) (Φ : SB X) (hΦ : ∀ x, π x = t₀ → (Φ : X → ℂ) x = 0) :
    ∃ F : SB W, extZero hι hπ t₀ hr F = Φ := by
  have hcl : IsClosed (Function.support (Φ : X → ℂ)) := (Φ.2.1.isClopen_fiber 0).compl.isClosed
  have hK : IsCompact (Function.support (Φ : X → ℂ)) := by
    have := Φ.2.2.isCompact
    rwa [tsupport, hcl.closure_eq] at this
  have hK' : IsCompact (ι ⁻¹' Function.support (Φ : X → ℂ)) :=
    hι.isInducing.isCompact_preimage' hK fun x hx => (hr x).2 fun h => hx (hΦ x h)
  refine ⟨⟨(Φ : X → ℂ) ∘ ι, mem_SB_of_subset (Φ.2.1.comp_continuous hι.continuous) hK' fun w hw => hw⟩, ?_⟩
  apply Subtype.ext
  funext x
  by_cases h : π x = t₀
  · rw [extZero_apply_off _ _ _ _ _ _ h, hΦ x h]
  · obtain ⟨w, rfl⟩ := (hr x).2 h
    rw [extZero_apply]
    rfl
end GlobalTheory.DetEqv.OpenPart
