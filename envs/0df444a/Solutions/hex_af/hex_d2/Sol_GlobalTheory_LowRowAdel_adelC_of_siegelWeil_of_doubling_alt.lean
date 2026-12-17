-- Prove2me | solution 1 for GlobalTheory.LowRowAdel.adelC_of_siegelWeil_of_doubling_alt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T11:09:18.26602+00:00
-- url     : https://prove2.me/submissions/04563bb8-51af-467f-902b-a865db95cea9

import Definitions.hex_53.hex_bf.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_DiscreteSpectrumResidualClassification
import Definitions.hex_37.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinitenessInputsRealData
import Definitions.hex_6c.hex_0b.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinResidues_AnisotropicGlobalForms_SecOfDm
import Definitions.hex_20.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinitenessInputsRealDataStatement
import Definitions.hex_56.hex_0f.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_FinitenessInputsRealData
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_cc.hex_6c.Thm_GlobalTheory_CartanInt_coshIntegral
import Theorems.hex_7f.hex_33.Thm_GlobalTheory_FockDecay_harmonicDecay
import Theorems.hex_5c.hex_0b.Thm_GlobalTheory_HarmModule_harmonicModule_of
import Theorems.hex_a6.hex_cd.Thm_GlobalTheory_LowRowAdel_deltaNorm_all
import Theorems.hex_70.hex_b0.Thm_GlobalTheory_PlaceTensor_placeModels
import Theorems.hex_68.hex_62.Thm_GlobalTheory_SeriesTie_IsRatScalar_intro
import Theorems.hex_5e.hex_b1.Thm_GlobalTheory_SingleBlock_localIntegralSingleBlock
import Theorems.hex_69.hex_c2.Thm_GlobalTheory_T_adelicLift_mem_cuspForm_multiplicitySpace
import Theorems.hex_56.hex_ac.Thm_GlobalTheory_T_adelicLift_scalar_of_innerProductFormula
import Theorems.hex_f3.hex_7c.Thm_GlobalTheory_T_finiteDatum_sourceLevelCharacter_law
import Theorems.hex_96.hex_9f.Thm_GlobalTheory_T_finiteZetaIntegral_eulerProduct_of_partialL
import Theorems.hex_55.hex_37.Thm_GlobalTheory_T_finiteZetaIntegral_thetaLift_eq_partialLValue
import Theorems.hex_28.hex_c9.Thm_GlobalTheory_T_fockVector_matrixCoefficient_formula
import Theorems.hex_84.hex_53.Thm_GlobalTheory_T_formalDegreeRealPlaceUpperBound_of_harishChandra
import Theorems.hex_0d.hex_f6.Thm_GlobalTheory_T_thetaLevelIndex_mul_schwartzNorm_formula
import Theorems.hex_52.hex_c3.Thm_GlobalTheory_T_twistedThetaLift_innerProductFormula_of_hypotheses
import Theorems.hex_14.hex_8a.Thm_GlobalTheory_T_unitaryMassLowerBound_of_orthonormalLatticeFrames
import Theorems.hex_09.hex_27.Thm_P2M_GlobalTheory_JointHarm_Minor_what__15a22b439849
import Theorems.hex_73.hex_b2.Thm_P2M_GlobalTheory_SW_RecSum_what__64d88fdf33d4
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9
import Theorems.hex_c7.hex_30.Thm_ResidueKilled_sec_of_dm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues Formalism.L2.Pj Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.FWT
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.IndefiniteRowSideFullHecke.TwistedLevelValues GlobalTheory.AdelicScalar GlobalTheory.LiftRows GlobalTheory.LowRow
open GlobalTheory GlobalTheory.LowRowAdel
namespace GlobalTheory.LowRowAdel
theorem _root_.solution : GlobalTheory.Published.CuspRapidDecay → GlobalTheory.Published.WeilSiegelFormulaUnitary → GlobalTheory.Published.SiegelWeilUnitaryConvergent →
    _root_.GlobalTheory.Published.DoublingMethodLocalZetaIntegrals → GlobalTheory.Published.UnramifiedDoublingGL → GlobalTheory.Published.BernsteinZelevinskyFiniteness →
    GlobalTheory.Published.FormalDegreeCompactDual → ∀ {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
    {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks) (F : Face D A),
    (∃ L : SizeData₂ D, Nonempty (ParameterChoice' D L)) → StdV D → AdelC R F := by
  intro hCusp hWS _hSWc hDbl hUnr hBZ hFD D G _ _ Pl0 T A Ks _ _ _ R F hL hStd
  have hHM : GlobalTheory.IndefiniteRowSideFullHecke.MatrixMinorProducts.HarmonicModule :=
    GlobalTheory.HarmModule.harmonicModule_of GlobalTheory.FockDecay.harmonicDecay GlobalTheory.CartanInt.coshIntegral
  have hLoc : GlobalTheory.IndefiniteRowSideFullHecke.LocalIntegralGL.LocalIntegralSingleBlock := GlobalTheory.SingleBlock.localIntegralSingleBlock
  have hPM : GlobalTheory.IndefiniteRowSideFullHecke.RestrictedTensorSplitting.PlaceModels D := GlobalTheory.PlaceTensor.placeModels D
  exact GlobalTheory.T.adelicLift_scalar_of_innerProductFormula R F (GlobalTheory.T.adelicLift_mem_cuspForm_multiplicitySpace hCusp R F) (GlobalTheory.T.finiteDatum_sourceLevelCharacter_law hLoc R F hPM)
    (GlobalTheory.T.twistedThetaLift_innerProductFormula_of_hypotheses hCusp hWS (_root_.ResidueKilled.sec_of_dm hDbl) R F hL)
    (GlobalTheory.T.fockVector_matrixCoefficient_formula hHM R F hPM) (deltaNorm_all D)
    (GlobalTheory.T.finiteZetaIntegral_eulerProduct_of_partialL R F (GlobalTheory.T.finiteZetaIntegral_thetaLift_eq_partialLValue hCusp hBZ hUnr R F)) (GlobalTheory.T.thetaLevelIndex_mul_schwartzNorm_formula hLoc R F hPM)
    (GlobalTheory.T.unitaryMassLowerBound_of_orthonormalLatticeFrames D hStd) (GlobalTheory.T.formalDegreeRealPlaceUpperBound_of_harishChandra hFD R F)
end GlobalTheory.LowRowAdel
