-- Prove2me | solution 1 for GlobalTheory.DetEqv.fibreSB_isLocallyConstant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:33:53.83532+00:00
-- url     : https://prove2.me/submissions/4da5249e-2b7d-489e-9615-77659f75fa4f

import Mathlib
import Definitions.hex_7d.hex_35.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MatrixMeasurableSpace
import Definitions.hex_50.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsSubquotientDetRepParInd
import Definitions.hex_4e.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VanishAt
import Definitions.hex_ac.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FibreSBEventuallySliceEq
import Theorems.hex_cc.hex_9a.Thm_GlobalTheory_DetEqv_fibreSB_eventually_slice_eq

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
theorem _root_.solution {X Z : Type} [TopologicalSpace X] [TopologicalSpace Z]
    [MeasurableSpace X] (m : MeasureTheory.Measure X)
    (Φ : X × Z → ℂ) (hl : IsLocallyConstant Φ) (hc : HasCompactSupport Φ) :
    IsLocallyConstant (fun z : Z => ∫ u, Φ (u, z) ∂m) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro z₀
  filter_upwards [fibreSB_eventually_slice_eq Φ hl hc z₀] with z hz
  simp only [hz]
end GlobalTheory.DetEqv
