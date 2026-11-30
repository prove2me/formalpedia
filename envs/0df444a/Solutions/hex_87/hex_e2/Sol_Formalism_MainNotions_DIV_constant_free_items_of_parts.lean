-- Prove2me | solution 1 for Formalism.MainNotions.DIV.constant_free_items_of_parts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T12:34:34.680352+00:00
-- url     : https://prove2.me/submissions/a83fddf2-e60c-4b48-8cff-f9e01456b8ee

import Mathlib
import Definitions.hex_26.hex_14.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_ParahoricIdxZ
import Definitions.hex_5b.hex_e3.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_DatumConjInv
import Definitions.hex_b6.hex_5a.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_DatumBlockEigen
import Definitions.hex_48.hex_3a.Def_Formalism_DoubleCosetMeasures_LowerUnipotentOrbits_LemmaU
import Definitions.hex_88.hex_a6.Def_Formalism_PeriodIntegrals_ExplicitFormulaCounts_UMultOne
import Definitions.hex_d3.hex_ec.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_FamilyAuxiliaryPrimeSize
import Definitions.hex_d3.hex_01.Def_Formalism_SharpRestriction_Divisibility_ZetaProductPairs
import Definitions.hex_15.hex_cd.Def_Formalism_SharpRestriction_Divisibility_InnerProductFormulaField
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_36.hex_d8.Def_Formalism_SharpRestriction_Divisibility_AbsolutelyIrreducibleSpan
import Definitions.hex_cc.hex_31.Def_Formalism_SharpRestriction_Divisibility_KudlaSiegelWeil
import Definitions.hex_07.hex_2e.Def_Formalism_SharpRestriction_Divisibility_CanonicalTranslateJets
import Definitions.hex_a8.hex_ba.Def_Formalism_SharpRestriction_Divisibility_PrimeDegreeVariant
import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_Divisibility_LocalQuadraticParts
import Definitions.hex_5b.hex_a3.Def_Formalism_SharpRestriction_Divisibility_PlaceRankTwoOne
import Definitions.hex_14.hex_c9.Def_Formalism_SharpRestriction_Divisibility_GoodPartEigenspaceKernelSplitting
import Definitions.hex_82.hex_ea.Def_Formalism_DoubleCosetMeasures_StatementV
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_26.hex_53.Def_Formalism_SharpRestriction_Divisibility_FamilyThetaDenominatorValues
import Definitions.hex_7a.hex_d4.Def_Formalism_SharpRestriction_Divisibility_AdmissibleRank_FreeFamilyOfLeavesAndAdmissible

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV
open Formalism.BasicNotions Formalism.BasicNotions.TH MeasureTheory
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.MainNotions.DIV
theorem _root_.solution {D : D7} {T : ThetaX D} (Z : DivX D) (G : Formalism.MainNotions.product_first_zeroth_parts.Th22 D) (X : Formalism.MainNotions.ZetaProductPairs.Loc D T)
    (SFF : Formalism.MainNotions.ZetaProductPairs.HeckeScalarStatement D) (SL1 : Formalism.MainNotions.ZetaProductPairs.LocalComputationOne) (SL2 : Formalism.MainNotions.ZetaProductPairs.DoublingComputation Z) (SL4 : Formalism.MainNotions.ZetaProductPairs.ThetaChainStatement T)
    (S0 : Formalism.MainNotions.ZetaProductPairs.UnfoldingStatement X) (SRE : Formalism.MainNotions.ZetaProductPairs.ExchangeStatement X) (SINT : Formalism.MainNotions.ZetaProductPairs.IntegralityStatement Z G)
    (hT : Formalism.MainNotions.ZetaProductPairs.Tied X) (link_brest_alt₂ : MultiplicityLeaves T G) (hk : Formalism.MainNotions.ZetaProductPairs.HeckeKernelCommutation D) : ConstantFreeMultiplicityItems Z X := by
  obtain ⟨b1, b2, b3, b5, b6, b7, b8g⟩ := link_brest_alt₂
  exact ⟨SFF b5, SL1, SL2, SL4 b2 b8g, S0 hT b1 b2 b3 b5 hk b8g, SRE hT b5, SINT b6 b7⟩
end Formalism.MainNotions.DIV
