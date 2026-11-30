-- Prove2me | solution 1 for GlobalTheory.DetEqv.fibreSB_hasCompactSupport
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T12:41:51.842878+00:00
-- url     : https://prove2.me/submissions/85d8f2ff-6593-408f-8bbf-61748a699060

import Mathlib
import Definitions.hex_7d.hex_35.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MatrixMeasurableSpace
import Definitions.hex_50.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsSubquotientDetRepParInd
import Definitions.hex_4e.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VanishAt
import Definitions.hex_ac.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FibreSBEventuallySliceEq
import Theorems.hex_71.hex_1b.Thm_GlobalTheory_DetEqv_fibreSB_isLocallyConstant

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
    HasCompactSupport (fun z : Z => ∫ u, Φ (u, z) ∂m) := by
  have hK : IsCompact (Prod.snd '' tsupport Φ) := hc.isCompact.image continuous_snd
  have hL := fibreSB_isLocallyConstant m Φ hl hc
  have hcl : IsClosed (Function.support (fun z : Z => ∫ u, Φ (u, z) ∂m)) :=
    (hL.isClopen_fiber 0).compl.isClosed
  refine hK.of_isClosed_subset (isClosed_tsupport _) ?_
  rw [tsupport, hcl.closure_eq]
  intro z hz
  by_contra hn
  apply hz
  have h0 : ∀ u, Φ (u, z) = 0 := fun u =>
    image_eq_zero_of_notMem_tsupport fun h => hn ⟨(u, z), h, rfl⟩
  simp [h0]
end GlobalTheory.DetEqv
