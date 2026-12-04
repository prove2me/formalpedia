-- Prove2me | solution 1 for GlobalTheory.WeightProbe.exists_symLift_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T09:56:49.942678+00:00
-- url     : https://prove2.me/submissions/743841c2-6b50-4298-b124-22cdd31c1512

import Mathlib
import Definitions.hex_e7.hex_30.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ThetaVV
import Definitions.hex_9a.hex_15.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_PowEqOneOfLocalLift
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_65.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SpanEqTopOfFunctionals
import Definitions.hex_70.hex_b4.Def_Development_AbelianVarietyTheory_Counterexamples_AbelianLawCounterexamples_ExistsDimOne
import Definitions.hex_b4.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_NonemptyLevelOfIsAlgClosed
import Definitions.hex_58.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsSymLiftGlobal
import Definitions.hex_a8.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ThetaCoordinatesExistUniqueSeparatePoints
import Definitions.hex_8f.hex_43.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsGenOfAssociated
import Definitions.hex_36.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_FunEqZeroOfAffine
import Definitions.hex_ac.hex_60.Def_Development_AbelianVarietyTheory_Counterexamples_JetSurvey_InVVwIffOfNotTorsion
import Theorems.hex_3d.hex_46.Thm_GlobalTheory_AbLaw_CubeAssembly_cube_and_sections
import Theorems.hex_c9.hex_7c.Thm_GlobalTheory_AbSquare_square_of_cube
import Theorems.hex_ac.hex_ab.Thm_GlobalTheory_IsGradedMap_neg
import Theorems.hex_55.hex_57.Thm_GlobalTheory_SymLiftGlobal_exists_lift_of_local
import Theorems.hex_61.hex_0a.Thm_GlobalTheory_SymLiftOdd_exists_symLift
import Theorems.hex_04.hex_2b.Thm_GlobalTheory_abelianSchemeLaws_all
import Theorems.hex_a2.hex_7d.Thm_GlobalTheory_exists_gen_negLB
import Theorems.hex_f6.hex_eb.Thm_GlobalTheory_kerPow_of_square
import Theorems.hex_67.hex_8d.Thm_GlobalTheory_symLift_odd
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.WeightProbe
variable {S : Scheme.{0}}
namespace GlobalTheory.WeightProbe
theorem _root_.solution (P : PolAV S) {N : ℕ} (hN : Odd N) {T : Over S} (x : T ⟶ P.A) (hx : x ^ N = 1) :
    ∃ U : ThetaGrp P.A P.L N T, SymLift P.A P.L N N x U := by
  have g := GlobalTheory.abelianSchemeLaws_all.1.globalFns
  have lft := (GlobalTheory.kerPow_of_square (GlobalTheory.AbSquare.square_of_cube
    GlobalTheory.AbLaw.CubeAssembly.cube_and_sections.1).1).2.2
  have neg := GlobalTheory.exists_gen_negLB g
  obtain ⟨θ, hθ⟩ := SymLiftGlobal.exists_lift_of_local g P.isAb P.isLB hN
    ((GlobalTheory.symLift_odd g lft neg).1 S P N hN T x hx).1
  obtain ⟨nu, hnu⟩ := neg S P N T
  exact SymLiftOdd.exists_symLift g P.isAb P.isLB hN hx θ hθ hnu
end GlobalTheory.WeightProbe
