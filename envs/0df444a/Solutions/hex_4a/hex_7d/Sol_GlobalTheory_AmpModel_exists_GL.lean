-- Prove2me | solution 1 for GlobalTheory.AmpModel.exists_GL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T09:50:16.880409+00:00
-- url     : https://prove2.me/submissions/90e660e6-7edb-4202-a49d-27b2bf53ec9e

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
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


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
theorem _root_.solution (M : RatModel o Ω) {W : M.Z.Opens} (hW : (W : Set M.Z).Nonempty) {I : Type} [Fintype I] [DecidableEq I]
    {A A' : Matrix I I Ω} (h0 : A * A' = 1) (h : ∀ z ∈ W, ∀ i j, A i j ∈ M.O z) (h' : ∀ z ∈ W, ∀ i j, A' i j ∈ M.O z) :
    ∃ u : GL I Γ(M.Z, W), (M.res W hW).mapMatrix u.val = A := by
  choose f hf using fun i j => (RatModel.mem_ringOn_iff_exists hW).1 (RatModel.mem_ringOn.2 fun z hz => h z hz i j)
  choose f' hf' using fun i j => (RatModel.mem_ringOn_iff_exists hW).1 (RatModel.mem_ringOn.2 fun z hz => h' z hz i j)
  have e₁ : (M.res W hW).mapMatrix (Matrix.of f) = A := Matrix.ext fun i j => (M.res_apply W hW _).trans (hf i j)
  have e₂ : (M.res W hW).mapMatrix (Matrix.of f') = A' := Matrix.ext fun i j => (M.res_apply W hW _).trans (hf' i j)
  have e : Matrix.of f * Matrix.of f' = 1 := Matrix.map_injective (M.res_injective W hW)
    (show (M.res W hW).mapMatrix _ = (M.res W hW).mapMatrix _ by rw [map_mul, e₁, e₂, map_one, h0])
  exact ⟨⟨Matrix.of f, Matrix.of f', e, mul_eq_one_comm.1 e⟩, e₁⟩
end GlobalTheory.AmpModel
