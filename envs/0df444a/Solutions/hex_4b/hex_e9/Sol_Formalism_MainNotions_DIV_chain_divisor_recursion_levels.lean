-- Prove2me | solution 1 for Formalism.MainNotions.DIV.chain_divisor_recursion_levels
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T21:38:46.189964+00:00
-- url     : https://prove2.me/submissions/5f92fb29-d4cd-494f-a63a-1c85665af003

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
import Theorems.hex_9c.hex_eb.Thm_Formalism_MainNotions_DIV_sumHkP_nonneg_rec
import Theorems.hex_6e.hex_e2.Thm_Formalism_MainNotions_DIV_lambda_lower_bound_of_lift
import Theorems.hex_99.hex_9f.Thm_Formalism_MainNotions_DIV_row_level_data_of_lift
import Theorems.hex_f7.hex_62.Thm_Formalism_MainNotions_DIV_square_hypotheses_of_leaves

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
theorem _root_.solution (D : D7) (L : SizeData₂ D) (Z : DivX D) (X20 : Formalism.MainNotions.InnerProductFormulaField.Loc D) {Am : AmbForm D (RowSide.sharp D)}
    (X36 : Formalism.MainNotions.AbsolutelyIrreducibleSpan.Loc D Am)
    (K : Formalism.MainNotions.AbsolutelyIrreducibleSpan.Consts) (Cl C Ch Ch' : ℝ) (S36 : Formalism.MainNotions.AbsolutelyIrreducibleSpan.Stmt D L Z X36 K C Ch Ch')
    (hAR : ArchimedeanTheoremFiveParts X36.ar) (pA : Formalism.MainNotions.InnerProductFormulaField.ConjugationNormInvariance D Z X20) (pN : Formalism.MainNotions.InnerProductFormulaField.IsotypicPartsNonzero D) (p3 : Formalism.MainNotions.InnerProductFormulaField.PointsLemma D Z)
    (p6 : Formalism.MainNotions.InnerProductFormulaField.LogEigenvalueLowerBound D L Cl) (hk : DV.KapRBase Z)
    (hsz : Cl * (D.R.f : ℝ) * (D.R.N D.R.m : ℝ) ^ 2 * L.La ≤ L.sc.b)
    (hG : Formalism.MainNotions.AbsolutelyIrreducibleSpan.HypGap D X36) (locJunk_chart : SquareLeaves D L Z X36 K) : Formalism.MainNotions.AbsolutelyIrreducibleSpan.aux₃ D L X36 C Ch Ch' := by
  have hD := row_level_data_of_lift D Z hk p3 _ (lambda_lower_bound_of_lift D Z X20 L _ _ pA pN p6 (sumHkP_nonneg_rec D) hsz)
  have A36 := square_hypotheses_of_leaves D L Z X36 K hAR hD locJunk_chart
  exact S36 ⟨hG, A36.1⟩ A36.2
end Formalism.MainNotions.DIV
