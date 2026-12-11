-- Prove2me | solution 1 for GlobalTheory.AscFinNe.left_inv_of_li
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-11T16:54:25.13552+00:00
-- url     : https://prove2.me/submissions/7ff46467-f775-49a3-90ba-aa931350c192

import Mathlib
import Definitions.hex_63.hex_de.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsAuxiliaryVectorWittDec
import Definitions.hex_f9.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContinuousReprSymm
import Definitions.hex_77.hex_01.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InfPartOneSubEInfSmul
import Definitions.hex_61.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HeisenbergOperatorThetaFunctionalMixedSourceMode
import Definitions.hex_b8.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HeisenbergThetaMixedModelTargetOfMixedModel
import Definitions.hex_29.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsThetaFunctionMixedCoordinateBumpMulCoreStatement
import Definitions.hex_ea.hex_65.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MixedModelTargetBumpMulCoreThetaExistsStatement
import Definitions.hex_2a.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaFunctionDeterminedByMixedCoordinatesStatement
import Definitions.hex_6c.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsAdelicBumpPeriodicUnderAdjointLatticeStatement
import Definitions.hex_b9.hex_13.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GenericCharacterEqRealPartCharOnBumpSupportStatement
import Definitions.hex_d4.hex_da.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PositiveRealPartTraceCharacterMemNhdsStatement
import Definitions.hex_c7.hex_13.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsCompactUnitriangularOfRationalMulMemCompactStatement
import Definitions.hex_4b.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FlatMapProductDatumEqUnitriangularIntegralBumpStatement
import Definitions.hex_36.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ClassConditionsIsotropicHomFromFirstMixedCoordinStatement
import Definitions.hex_75.hex_15.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ClassConditionsCoreFromMixedCoordinateFunctionStatement
import Definitions.hex_27.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnfoldingConditionsFromSecondMixedCoordinateStatement
import Definitions.hex_02.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsUnfoldingFlatMapNeZeroFullRank
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_49.hex_d1.Thm_Formalism_FourierDecayAlt_P_Wd6_EC_transpose
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_72.hex_02.Thm_GlobalTheory_SplitHecke_IntM_transpose
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.SepRows GlobalTheory.Asc
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.FinPl (Lat idAt idOff intAt grpAt grpOff MxAt latV latA InK MonoAt OrthAt PrimAt ColsAt)
open scoped nonZeroDivisors ContDiff
open GlobalTheory.AscFin
noncomputable section
open GlobalTheory GlobalTheory.AscFinNe
variable {D : D7}
namespace GlobalTheory.AscFinNe
theorem _root_.solution {n ρ : ℕ} (x₀ : Matrix (Fin n) (Fin ρ) D.host.E) (h : LinearIndependent D.host.E x₀.transpose) :
    ∃ L : Matrix (Fin ρ) (Fin n) D.host.E, L * x₀ = 1 := by
  have hinj : Function.Injective (Matrix.toLin' x₀) := by
    show Function.Injective x₀.mulVec
    exact mulVec_injective_iff.mpr h
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective (Matrix.toLin' x₀) (LinearMap.ker_eq_bot.2 hinj)
  refine ⟨LinearMap.toMatrix' g, ?_⟩
  conv_lhs => rw [← LinearMap.toMatrix'_toLin' x₀]
  rw [← LinearMap.toMatrix'_comp, hg, LinearMap.toMatrix'_id]
end GlobalTheory.AscFinNe
