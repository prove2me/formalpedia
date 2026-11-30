-- Prove2me | solution 1 for GlobalTheory.DetEqv.OpenPart.extZero_apply_off
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:31:55.888344+00:00
-- url     : https://prove2.me/submissions/9513edda-c586-449c-903d-d987cd897e44

import Mathlib
import Definitions.hex_7d.hex_35.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MatrixMeasurableSpace
import Definitions.hex_50.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsSubquotientDetRepParInd
import Definitions.hex_4e.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VanishAt
import Definitions.hex_ac.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FibreSBEventuallySliceEq
import Definitions.hex_27.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapEqZeroOfFiberIntegral
import Definitions.hex_2b.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LinearChangeOfVariablesLocalFieldMatrix
import Definitions.hex_3b.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitWeilEquivariantFunctionalUnique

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
    (hr : ∀ x, x ∈ range ι ↔ π x ≠ t₀) (F : SB W) (x : X) (hx : π x = t₀) :
    (extZero hι hπ t₀ hr F : X → ℂ) x = 0 :=
  Function.extend_apply' _ _ _ fun h => (hr x).1 h hx
end GlobalTheory.DetEqv.OpenPart
