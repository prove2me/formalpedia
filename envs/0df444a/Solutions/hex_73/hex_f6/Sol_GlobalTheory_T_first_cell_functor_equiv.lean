-- Prove2me | solution 1 for GlobalTheory.T.first_cell_functor_equiv
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T07:05:43.572217+00:00
-- url     : https://prove2.me/submissions/0401fe92-2070-4c49-8d58-909ea96c2cc6

import Mathlib
import Definitions.hex_8d.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FirstCellFunctorEquiv
import Mathlib
import Definitions.hex_eb.hex_85.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_GeometricLemmaFiltration
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_97.hex_41.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_BernsteinUnitaryProductIrreducible
import Definitions.hex_5c.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubSmulMemOfEquiv
import Definitions.hex_3a.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FirstCellFunctorEquivStatement
import Theorems.hex_2c.hex_30.Thm_GlobalTheory_CellFirstDet_cellFirst_det_equiv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL Matrix
set_option maxHeartbeats 1000000
theorem solution : ∀ {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (χ₁ χ₂ : kˣ →* ℂˣ), IsSmoothChar χ₁ → IsSmoothChar χ₂ → ∀ (u v : ℕ), ∃ (f : ∀ i, (Σ j, Fin ((GlobalTheory.DetProdCells.cellFirst u v).1 i j)) ≃ Two (Fin (u + 1)) (Fin v) i) (g : ∀ j, (Σ i, Fin ((GlobalTheory.DetProdCells.cellFirst u v).1 i j)) ≃ Two (Fin 1) (Fin (u + v)) j), Nonempty (Representation.Equiv ((cellFunctor f g ((extTensor (detRep (Fin (u + 1)) χ₁) (detRep (Fin v) χ₂)).comp (leviTwo k (Fin (u + 1)) (Fin v)).symm.toMonoidHom)).comp (leviTwo k (Fin 1) (Fin (u + v))).toMonoidHom) (extTensor (detRep (Fin 1) (χ₁ * absPow k (-(u : ℂ) / 2))) (prod₂ (detRep (Fin u) (χ₁ * absPow k (1 / 2))) (detRep (Fin v) χ₂)))) := by
  first | exact @GlobalTheory.CellFirstDet.cellFirst_det_equiv | exact GlobalTheory.CellFirstDet.cellFirst_det_equiv | (intros; apply GlobalTheory.CellFirstDet.cellFirst_det_equiv <;> assumption)
