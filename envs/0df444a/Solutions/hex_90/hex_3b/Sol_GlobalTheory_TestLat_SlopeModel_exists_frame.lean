-- Prove2me | solution 1 for GlobalTheory.TestLat.SlopeModel.exists_frame
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T21:47:16.261136+00:00
-- url     : https://prove2.me/submissions/ade382d5-3088-4c54-baf1-600b3a6cfa74

import Definitions.hex_70.hex_bc.Def_Development_AbelianVarietyTheory_Statements_CuspidalUnitaryTwists_SlopeE
import Definitions.hex_98.hex_3b.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_PairingNondegenerateHolds
import Definitions.hex_c3.hex_5a.Def_Formalism_GradedWeylDivisibility_DualWeylDominanceOf
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_11.hex_80.Def_Development_AbelianVarietyTheory_Statements_CuspidalUnitaryTwists_IsCyclotomicExtensionFourSlopeModelField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Indef.Tree.ArchimedeanLeafBounds.Cuts
open scoped Matrix ComplexOrder Kronecker MatrixOrder
noncomputable section
open GlobalTheory GlobalTheory.TestLat GlobalTheory.TestLat.SlopeModel
namespace GlobalTheory.TestLat.SlopeModel
theorem _root_.solution {N : ℕ} {H : Matrix (Fin N) (Fin N) ℂ} (hH : H.PosDef) :
    ∃ X : Matrix (Fin N) (Fin N) ℂ, IsUnit X.det ∧ (X⁻¹)ᴴ * X⁻¹ = H := by
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 hH.posSemidef.nonneg
  have hu : IsUnit B.det := by
    have h := (Matrix.isUnit_iff_isUnit_det _).1 hH.isUnit
    rw [hB, Matrix.det_mul] at h
    exact isUnit_of_mul_isUnit_right h
  refine ⟨B⁻¹, Matrix.isUnit_nonsing_inv_det B hu, ?_⟩
  rw [Matrix.nonsing_inv_nonsing_inv B hu, hB]
  rfl
end GlobalTheory.TestLat.SlopeModel
