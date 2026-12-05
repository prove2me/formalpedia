-- Prove2me | solution 1 for GlobalTheory.SmGL.RowOneCell.rowJac_swap_equiv
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:50:00.162271+00:00
-- url     : https://prove2.me/submissions/137f5297-f4c7-405e-8b02-b5743f22bc82

import Mathlib
import Definitions.hex_ed.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSmoothColRep
import Definitions.hex_8d.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FirstCellFunctorEquiv
import Definitions.hex_58.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_GeometricLemmaCellOneBlockSwapEquiv
import Definitions.hex_37.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelativeJacquetRepEquivRow
import Theorems.hex_9a.hex_ad.Thm_GlobalTheory_SmGL_RowOneCell_piTensor_colRep_apply
import Theorems.hex_e5.hex_b9.Thm_GlobalTheory_SmGL_RowOneCell_rowJac_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SmGL.RowOneCell Matrix
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.SmGL GlobalTheory.SmGL.RowOneCell
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
theorem solution : ∀ {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] (χ₁ χ₂ : kˣ →* ℂˣ) (u v : ℕ),
    Nonempty (Representation.Equiv ((relJac (rowPart u v) ((extTensor (detRep (Fin u) χ₁)
      (detRep (Fin (v + 1)) χ₂)).comp (leviTwo k (Fin u) (Fin (v + 1))).symm.toMonoidHom)).comp
        (swapBlocks k fun i j => Fin (sz u v i j))) (piTensor (colRep χ₁ χ₂ u v))) := by
  intro k _ _ _ _ χ₁ χ₂ u v
  refine ⟨.mk (cellLineEquiv χ₁ χ₂ u v) fun x => LinearMap.ext fun z => ?_⟩
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [rowJac_apply, piTensor_colRep_apply, map_smul]
