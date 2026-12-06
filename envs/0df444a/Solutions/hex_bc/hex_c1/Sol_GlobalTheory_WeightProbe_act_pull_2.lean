-- Prove2me | solution 2 for GlobalTheory.WeightProbe.act_pull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T01:32:46.473167+00:00
-- url     : https://prove2.me/submissions/04799811-7b72-46f9-a0e6-b855c26ecf13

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
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_b4.hex_17.Thm_GlobalTheory_Cartier_SecMaps_isGen
import Theorems.hex_05.hex_3a.Thm_GlobalTheory_CommPairing_whisker_translT
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_76.hex_f6.Thm_GlobalTheory_SymLiftGlobal_exists_symLift_pull_val
import Theorems.hex_7b.hex_34.Thm_GlobalTheory_SymLiftOdd_symLift_unique
import Theorems.hex_62.hex_89.Thm_GlobalTheory_TorsionFixedAut_whisker_translT
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_f5.hex_d6.Thm_GlobalTheory_VVRank_isTwistPull_of_sv
import Theorems.hex_17.hex_e7.Thm_GlobalTheory_VVRank_sv_of_isTwistPull
import Theorems.hex_fd.hex_73.Thm_GlobalTheory_VVRank_sv_pullS
import Theorems.hex_04.hex_2b.Thm_GlobalTheory_abelianSchemeLaws_all
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_e8.hex_0e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pt_eq
import Theorems.hex_22.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_corr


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
open GlobalTheory.IndefiniteRowSideFullHecke.SectionsGroupRank VVCompare CommPairing
namespace GlobalTheory.WeightProbe
theorem _root_.solution (P : PolAV S) {N : ℕ} (hN : Odd N) {T T' : Over S} (u : T' ⟶ T) {x : T ⟶ P.A}
    {θ : ThetaGrp P.A P.L N T} {θ' : ThetaGrp P.A P.L N T'} (H : SymLift P.A P.L N N x θ)
    (H' : SymLift P.A P.L N N (u ≫ x) θ') {s t : LB.Sec (LPow P.A P.L N T)} (a : IsActOf P.A P.L N θ s t) :
    IsActOf P.A P.L N θ' (pullS P.A N u s) (pullS P.A N u t) := by
  obtain ⟨ξ, Hξ, v⟩ := SymLiftGlobal.exists_symLift_pull_val P.isLB u H
  have c := SymLiftOdd.symLift_unique GlobalTheory.abelianSchemeLaws_all.1.globalFns P.isAb P.isLB hN θ' ξ H' Hξ
  refine VVCompare.isTwistPull_of_sv P.A P.isLB θ'.isGen fun y J hJ => ?_
  have e : tval θ' (𝟙 _) y J = tval θ (𝟙 _ ≫ (u ▷ P.A).left) y J := (val_corr hJ c _).trans (v _ _ y J hJ)
  have e' : (𝟙 _ ≫ (translT P.A θ'.pt).left) ≫ (u ▷ P.A).left =
      (𝟙 _ ≫ (u ▷ P.A).left) ≫ (translT P.A θ.pt).left := by
    rw [H'.pt_eq, H.pt_eq, Category.assoc, Category.assoc, ← Over.comp_left, ← Over.comp_left, whisker_translT]
  rw [VVCompare.sv_pullS P.A _ u t _ y hJ, VVCompare.sv_pullS P.A _ u s _ y hJ, e']
  exact (VVCompare.sv_of_isTwistPull P.A a _ y hJ).trans (congrArg (fun q => Units.val q * _) e.symm)
end GlobalTheory.WeightProbe
