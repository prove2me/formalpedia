-- Prove2me | solution 1 for PositivityTheory.HtPt.Gd.generatesDiff_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T12:54:29.606917+00:00
-- url     : https://prove2.me/submissions/10aeb3e8-9ad8-463b-a94f-27428d1828f6

import Definitions.hex_c4.hex_03.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_GdDual
import Definitions.hex_09.hex_d5.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LeadMinor
import Definitions.hex_1f.hex_b8.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_GdChart
import Theorems.hex_9e.hex_91.Thm_PositivityTheory_HtPt_Gd_map_mem_span

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField GlobalTheory.CompanionTheory.Ar.HT TensorProduct
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Gd
variable {A K : Type} [CommRing A] [Field K] [Algebra A K] {C O : Type} [Field C] [CommRing O]
  [Algebra O C] {E : Type} [Field E] [NumberField E]
namespace PositivityTheory.HtPt.Gd
theorem _root_.solution (φ : A →+* O) (ψ : K →+* C)
    (h : ∀ a, ψ (algebraMap A K a) = algebraMap O C (φ a)) {σ : E →+* K} {d : A}
    (hd : GeneratesDiff σ d) : GeneratesDiff (ψ.comp σ) (φ d) := by
  unfold GeneratesDiff at hd ⊢
  apply le_antisymm
  · rw [Submodule.span_singleton_le_iff_mem, ← h]
    refine map_mem_span φ ψ h ?_ (hd.le (Submodule.mem_span_singleton_self _))
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨x, hx, rfl⟩
  · rw [Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    refine map_mem_span φ ψ h ?_ (hd.ge (Submodule.subset_span ⟨x, hx, rfl⟩))
    rintro _ rfl
    exact h d
end PositivityTheory.HtPt.Gd
