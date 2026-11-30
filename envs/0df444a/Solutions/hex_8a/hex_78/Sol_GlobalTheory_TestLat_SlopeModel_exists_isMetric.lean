-- Prove2me | solution 1 for GlobalTheory.TestLat.SlopeModel.exists_isMetric
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T14:43:39.667064+00:00
-- url     : https://prove2.me/submissions/dec4d5bd-0c62-4698-b40b-1d4f68e1439f

import Definitions.hex_70.hex_bc.Def_Development_AbelianVarietyTheory_Statements_CuspidalUnitaryTwists_SlopeE
import Definitions.hex_98.hex_3b.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_PairingNondegenerateHolds
import Definitions.hex_c3.hex_5a.Def_Formalism_GradedWeylDivisibility_DualWeylDominanceOf
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_11.hex_80.Def_Development_AbelianVarietyTheory_Statements_CuspidalUnitaryTwists_IsCyclotomicExtensionFourSlopeModelField
import Theorems.hex_2d.hex_e0.Thm_Formalism_L2_Col_map_inv_matrix
import Theorems.hex_f6.hex_73.Thm_Formalism_L2_DIV_ps_factor

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open NumberField
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Indef.Tree.ArchimedeanLeafBounds.Cuts
open scoped Matrix ComplexOrder Kronecker MatrixOrder
noncomputable section
namespace GlobalTheory.TestLat.SlopeModel
variable {K : Type} [Field K] [NumberField K] [StarRing K] {ι : Type} [Fintype ι] {n N : ℕ} {C : Type}
open NumberField in
open scoped Matrix ComplexOrder in
open scoped Kronecker MatrixOrder in
variable {K : Type} [Field K] [NumberField K] [StarRing K] {ι : Type} [Fintype ι] {n N : ℕ}
  {C : Type} in
omit [StarRing K] in
private lemma exists_isMetric_of_posDef_map (H : Matrix (Fin N) (Fin N) K)
    (hH : ∀ φ : K →+* ℂ, (H.map φ).PosDef) : ∃ X, _root_.GlobalTheory.TestLat.IsMetric H X := by
  choose B hB hT using fun v : InfinitePlace K => _root_.Formalism.L2.DIV.ps_factor (hH v.embedding)
  have hu : ∀ v, IsUnit ((B v)ᴴ).det := fun v => by
    rw [Matrix.det_conjTranspose]
    exact (hB v).star
  refine ⟨fun v => ((B v)ᴴ)⁻¹, fun v => ⟨Matrix.isUnit_nonsing_inv_det _ (hu v), ?_⟩⟩
  rw [Matrix.nonsing_inv_nonsing_inv _ (hu v), Matrix.conjTranspose_conjTranspose, ← hT]
end GlobalTheory.TestLat.SlopeModel
end
end

set_option autoImplicit false
open NumberField
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Indef.Tree.ArchimedeanLeafBounds.Cuts
open scoped Matrix ComplexOrder Kronecker MatrixOrder
noncomputable section
open GlobalTheory GlobalTheory.TestLat GlobalTheory.TestLat.SlopeModel
variable {K : Type} [Field K] [NumberField K] [StarRing K] {ι : Type} [Fintype ι] {n N : ℕ} {C : Type}
open NumberField
open scoped Matrix ComplexOrder
open scoped Kronecker MatrixOrder
variable {K : Type} [Field K] [NumberField K] [StarRing K] {ι : Type} [Fintype ι] {n N : ℕ}
  {C : Type}
omit [StarRing K]
namespace GlobalTheory.TestLat.SlopeModel
namespace _root_.GlobalTheory.TestLat.SlopeModel
theorem _root_.solution (H : Matrix (Fin N) (Fin N) K)
    (hH : ∀ φ : K →+* ℂ, (H.map φ).PosDef) :
    (∃ X, _root_.GlobalTheory.TestLat.IsMetric H X) ∧ ∃ X, _root_.GlobalTheory.TestLat.IsMetric (H⁻¹)ᵀ X := by
  refine ⟨exists_isMetric_of_posDef_map H hH, exists_isMetric_of_posDef_map _ fun φ => ?_⟩
  rw [Matrix.transpose_map, _root_.Formalism.L2.Col.map_inv_matrix]
  exact (hH φ).inv.transpose
end _root_.GlobalTheory.TestLat.SlopeModel
end GlobalTheory.TestLat.SlopeModel
