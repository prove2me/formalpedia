-- Prove2me | solution 1 for GlobalTheory.DetEqv.fibre_integral_mem_SB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:50:18.707809+00:00
-- url     : https://prove2.me/submissions/a98a61d9-1a92-41ac-8d16-099d080d2362

import Mathlib
import Definitions.hex_7d.hex_35.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MatrixMeasurableSpace
import Definitions.hex_50.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsSubquotientDetRepParInd
import Definitions.hex_4e.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VanishAt
import Definitions.hex_ac.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FibreSBEventuallySliceEq
import Theorems.hex_71.hex_1b.Thm_GlobalTheory_DetEqv_fibreSB_isLocallyConstant
import Theorems.hex_b2.hex_6a.Thm_GlobalTheory_DetEqv_fibreSB_hasCompactSupport

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.DetEqv
open Set Filter Topology
namespace GlobalTheory.DetEqv
theorem _root_.solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] [MeasurableSpace k] [BorelSpace k] (ν : MeasureTheory.Measure k) [ν.IsAddHaarMeasure]
    (Z : Type) [TopologicalSpace Z] (p : ℕ) (Φ : (Fin p → k) × Z → ℂ), Φ ∈ GlobalTheory.SplitWeil.SB ((Fin p → k) × Z) →
      (fun z : Z => ∫ u, Φ (u, z) ∂(MeasureTheory.Measure.pi fun _ : Fin p => ν)) ∈ GlobalTheory.SplitWeil.SB Z := by
  intro k _ _ _ _ _ _ ν _ Z _ p Φ h
  exact ⟨fibreSB_isLocallyConstant _ Φ h.1 h.2, fibreSB_hasCompactSupport _ Φ h.1 h.2⟩
end GlobalTheory.DetEqv
