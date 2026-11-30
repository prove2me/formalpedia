-- Prove2me | solution 1 for GlobalTheory.PointUnif.exists_hermForm_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T11:02:34.437148+00:00
-- url     : https://prove2.me/submissions/dea6c2b8-2017-4ccd-86f7-2ee0e9334c68

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_6e.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TangentBijectionOfValues
import Definitions.hex_cf.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsUniqueTangentLift
import Definitions.hex_f1.hex_70.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_PushEquivSymmLeft
import Definitions.hex_ff.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_HermitianTraceForms_IsLocallyConstantRankAtStalkEigenSub
import Definitions.hex_ba.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_TateIsoExistsLiftOfTwoData
import Definitions.hex_5e.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_EpsPtScaleZero
import Definitions.hex_9a.hex_24.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsUniformisationOfPoint
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.PointUnif
open GlobalTheory.EigenSplit
variable {E : Type} [Field E] [NumberField E]
namespace GlobalTheory.PointUnif
theorem _root_.solution {g g' : ℕ} (Hm : Matrix (Fin g') (Fin g') ℂ) (hH : Hm.IsHermitian)
    (F : (Fin g → ℂ) →ₗ[ℂ] (Fin g' → ℂ)) :
    ∃ Hm' : Matrix (Fin g) (Fin g) ℂ, Hm'.IsHermitian ∧ ∀ z w, hermForm Hm' z w = hermForm Hm (F z) (F w) := by
  obtain ⟨M, rfl⟩ := Matrix.toLin'.surjective F
  refine ⟨(M.map star).conjTranspose * Hm * M.map star, Matrix.isHermitian_conjTranspose_mul_mul _ hH, fun z w => ?_⟩
  have e1 : (M.map star).conjTranspose = M.transpose := by ext; simp
  have e2 : star (M.mulVec w) = (M.map star).mulVec (star w) := by
    ext i; simp [Matrix.mulVec, dotProduct]
  simp only [hermForm, Matrix.toLin'_apply]
  rw [e1, e2, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
end GlobalTheory.PointUnif
