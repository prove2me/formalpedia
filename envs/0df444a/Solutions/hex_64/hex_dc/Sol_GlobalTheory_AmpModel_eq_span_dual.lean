-- Prove2me | solution 1 for GlobalTheory.AmpModel.eq_span_dual
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T09:50:11.785599+00:00
-- url     : https://prove2.me/submissions/f1538801-8db8-4197-a91c-61324eba5308

import Mathlib
import Definitions.hex_9c.hex_d5.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_ImmersedBy
import Definitions.hex_d6.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissiblePadicIntMaximalIdeal
import Definitions.hex_0c.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LinearIndependentOfDetMemNonZeroDivisors
import Definitions.hex_43.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GeometricallyIntegralIffGeometricallyConnectedOf
import Definitions.hex_06.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_PolBaseChangeOfRelAmpleLocal
import Definitions.hex_e8.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverMorphismRestrictOfRelAmple
import Definitions.hex_c6.hex_16.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsHeckeQuotientTriple
import Definitions.hex_7e.hex_00.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CardZerosOnTorsionLeOfSymmetricVeryAmple
import Definitions.hex_44.hex_75.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsPowerSectionOfChartFunctions
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_db.hex_7c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabComp
import Definitions.hex_b2.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_EqOfValFGeneric
import Theorems.hex_07.hex_19.Thm_GlobalTheory_AmpModel_mem_span_rows_iff
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_17.hex_3f.Thm_GlobalTheory_FamFree_IsSecBasis_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ZH ReciprocityTheory.ChartRestriction.G.Out Classical
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.AmpModel
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω]
namespace GlobalTheory.AmpModel
theorem _root_.solution (A : Subalgebra o Ω) {J : Type} [Fintype J] [DecidableEq J] {b B : Matrix J J Ω} (hb : b.det ≠ 0)
    (hB : B.det ≠ 0) (h : ∀ w, w ∈ Submodule.span A (Set.range B) ↔ ∀ v ∈ Submodule.span A (Set.range b), w ⬝ᵥ v ∈ A) :
    Submodule.span A (Set.range b) = Submodule.span A (Set.range (B⁻¹).transpose) := by
  have hB' : (B⁻¹).transpose.det ≠ 0 := by
    rw [Matrix.det_transpose]; exact (Matrix.isUnit_nonsing_inv_det _ hB.isUnit).ne_zero
  have e : ((B⁻¹).transpose)⁻¹ = B.transpose := by
    rw [Matrix.transpose_nonsing_inv, Matrix.nonsing_inv_nonsing_inv _ (by rw [Matrix.det_transpose]; exact hB.isUnit)]
  ext v
  rw [mem_span_rows_iff A hB', e, Matrix.vecMul_transpose]
  refine ⟨fun hv i => (h (B i)).1 (Submodule.subset_span ⟨i, rfl⟩) v hv, fun hv => (mem_span_rows_iff A hb v).2 fun i => ?_⟩
  have h₁ : (b⁻¹).transpose i ∈ Submodule.span A (Set.range B) := (h _).2 fun v' hv' => by
    rw [dotProduct_comm]; exact (mem_span_rows_iff A hb v').1 hv' i
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun A).1 h₁
  show v ⬝ᵥ (b⁻¹).transpose i ∈ A
  rw [← hc, dotProduct_sum]
  refine sum_mem fun k _ => ?_
  rw [dotProduct_smul, dotProduct_comm]
  exact A.mul_mem (c k).2 (hv k)
end GlobalTheory.AmpModel
