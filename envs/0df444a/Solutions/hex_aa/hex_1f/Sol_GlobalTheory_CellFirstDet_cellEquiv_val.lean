-- Prove2me | solution 1 for GlobalTheory.CellFirstDet.cellEquiv_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T03:09:13.244595+00:00
-- url     : https://prove2.me/submissions/6529101c-aa51-4ca1-837b-c5ad8fa7c017

import Mathlib
import Definitions.hex_eb.hex_85.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_GeometricLemmaFiltration
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_97.hex_41.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_BernsteinUnitaryProductIrreducible
import Definitions.hex_5c.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubSmulMemOfEquiv
import Definitions.hex_dc.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviBlockRepEquivFirst
import Definitions.hex_8d.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FirstCellFunctorEquiv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL Matrix
noncomputable section
open GlobalTheory GlobalTheory.CellFirstDet
open DetProdCells
open scoped TensorProduct
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable (χ₁ χ₂ : kˣ →* ℂˣ) (u v : ℕ)
namespace GlobalTheory.CellFirstDet
theorem _root_.solution (hχ₁ : IsSmoothChar χ₁) (F : CellSp χ₁ χ₂ u v) (y : GL (Fin (u + v)) k) :
    (cellEquiv χ₁ χ₂ u v hχ₁ F).1.1 y = theta χ₁ χ₂ u v (F.1.1 (leviTwo k (Fin 1) (Fin (u + v)) (1, y))) := rfl
end GlobalTheory.CellFirstDet
