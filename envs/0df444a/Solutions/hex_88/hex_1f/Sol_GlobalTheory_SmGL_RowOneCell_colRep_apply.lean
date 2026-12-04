-- Prove2me | solution 1 for GlobalTheory.SmGL.RowOneCell.colRep_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T20:28:37.116752+00:00
-- url     : https://prove2.me/submissions/77429685-64a1-4859-ad0f-4972c184423e

import Mathlib
import Definitions.hex_ed.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSmoothColRep
import Definitions.hex_8d.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FirstCellFunctorEquiv
import Definitions.hex_58.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_GeometricLemmaCellOneBlockSwapEquiv
import Definitions.hex_37.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelativeJacquetRepEquivRow
import Theorems.hex_98.hex_c6.Thm_GlobalTheory_GLp_ParInd_InQ_det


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
namespace GlobalTheory.SmGL.RowOneCell
theorem _root_.solution (χ₁ χ₂ : kˣ →* ℂˣ) (u v : ℕ) (j : Bool) (g : Levi k fun i => Fin (sz u v i j))
    (w : ℂ ⊗[ℂ] ℂ) :
    colRep χ₁ χ₂ u v j g w =
      ((χ₁ (GeneralLinearGroup.det (g false)) * colChar v χ₂ j (GeneralLinearGroup.det (g true)) : ℂˣ) : ℂ) • w := by
  rw [colRep, MonoidHom.comp_apply]
  exact CellFirstDet.extTensor_detRep_apply _ _ _ w
end GlobalTheory.SmGL.RowOneCell
