-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.HopfC.cup1_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T21:27:57.196183+00:00
-- url     : https://prove2.me/submissions/3441b96d-1166-4853-be0c-881c6d14544c

import Mathlib
import Definitions.hex_7e.hex_2c.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_HodgeWedgeFields_H1CommutesBaseChange
import Definitions.hex_cd.hex_18.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Cup1CoboundaryMemBoundaries
import Definitions.hex_0f.hex_51.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ShuffleCoboundaryFormulaStatement
import Definitions.hex_02.hex_6c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ShuffleCoboundaryDegreeZeroStatement
import Definitions.hex_44.hex_92.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ShuffleCup1FormulaPositiveDegreeStatement
import Definitions.hex_fd.hex_d7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ShuffleCup1DegreeZeroFormulaStatement
import Definitions.hex_64.hex_cd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BisimplicialValueOfFactorPullbacksStatement
import Definitions.hex_09.hex_9a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DegenerateFaceOfOneCocycleEqZeroStatement
import Definitions.hex_ad.hex_9a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContractionNaturalInFaceMapsStatement
import Definitions.hex_e6.hex_fb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContractionMulLeftRightAndOneStatement
import Definitions.hex_e4.hex_4d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContractionLinearInFunctionalStatement
import Definitions.hex_63.hex_86.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitUniversalEqPullbackBoxEvaluationStatement
import Definitions.hex_2e.hex_62.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BoxEvaluationPullbackLeftRightStatement
import Definitions.hex_ab.hex_35.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContractionLoweringDerivationFormulaStatement
import Definitions.hex_71.hex_79.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LowDegreeCocyclesLiftToNerveStatement
import Definitions.hex_3d.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LowDegreeComparisonIndependentOfChoiceStatement
import Definitions.hex_8b.hex_f7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CupProductCompatibleWithComparisonStatement
import Definitions.hex_25.hex_eb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SteinCocyclesDegreeZeroAreConstantsStatement
import Definitions.hex_cd.hex_52.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteFunctorCategoryOfMeetLatticeStatement
import Definitions.hex_6a.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_VectorSpaceHasBasisOfDimensionStatement
import Definitions.hex_60.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExteriorSquareTransportAlongEquivStatement
import Definitions.hex_af.hex_aa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TransferSumProjectionsDegreeZero
import Theorems.hex_4c.hex_b0.Thm_GlobalTheory_CechDR_SemiHom_coe_mOm
import Theorems.hex_f6.hex_23.Thm_GlobalTheory_CompanionTheory_HopfC_pr_id
import Theorems.hex_db.hex_dd.Thm_GlobalTheory_sectionsOn_equivOfSMul_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.CechDR.SemiHom.coe_mOm
attribute [local simp] GlobalTheory.sectionsOn.equivOfSMul_apply



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TensorProduct Opposite MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR MainStatements.Hodge
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HopfC
variable {R : Type} [CommRing R] {C : Type} [Category.{0} C] {F : C ⥤ CommAlgCat.{0} R}
namespace GlobalTheory.CompanionTheory.HopfC
theorem _root_.solution (x : Cn F 1) : cup1 F 0 x 1 = x := by
  rw [GlobalTheory.CompanionTheory.HopfC.cup1_apply, _root_.map_one, _root_.mul_one]
  first
    | exact (GlobalTheory.CompanionTheory.HopfC.pr_congr (n := 1) (m := 1) (e := GlobalTheory.CompanionTheory.HopfC.fr 0) (e' := OrderHom.id)
        (fun i => Fin.ext rfl) x).trans (GlobalTheory.CompanionTheory.HopfC.pr_id x)
    | exact (GlobalTheory.CompanionTheory.HopfC.pr_congr (n := 1) (m := 1) (e := GlobalTheory.CompanionTheory.HopfC.fr 0) (e' := OrderHom.id)
        (fun i => by ext; simp [GlobalTheory.CompanionTheory.HopfC.fr]) x).trans (GlobalTheory.CompanionTheory.HopfC.pr_id x)
    | exact calc GlobalTheory.CompanionTheory.HopfC.pr F (GlobalTheory.CompanionTheory.HopfC.fr 0) x = GlobalTheory.CompanionTheory.HopfC.pr F OrderHom.id x :=
          GlobalTheory.CompanionTheory.HopfC.pr_congr (fun i => Fin.ext rfl) x
        _ = x := GlobalTheory.CompanionTheory.HopfC.pr_id x
end GlobalTheory.CompanionTheory.HopfC
