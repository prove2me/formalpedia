-- Prove2me | solution 1 for Formalism.MainNotions.DIV.lift_hypotheses_with_second_lemma
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T16:29:56.843986+00:00
-- url     : https://prove2.me/submissions/95adfe9c-fcd8-49d2-a4ba-55ef391b7726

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
import Theorems.hex_6c.hex_5d.Thm_Formalism_MainNotions_DIV_lift_hypotheses_of_parts
import Theorems.hex_ca.hex_3f.Thm_Formalism_MainNotions_DIV_first_lemma_all_clauses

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
open Formalism.BasicNotions Formalism.BasicNotions.DV
open Formalism.BasicNotions.TH
namespace Formalism.MainNotions.DIV
theorem _root_.solution (D : D7) (Z : DivX D) (T : ThetaX D) (A : ProvA) (X : Formalism.MainNotions.InnerProductFormulaField.Loc D)
    (h1 : Formalism.MainNotions.SchurIrreducible.ArchimedeanRallisFirst A) (hL2 : Formalism.MainNotions.ZetaProductPairs.L2 Z) (hV : Formalism.MainNotions.PrimeDegreeVariant.ThetaUpInV0 D)
    (h3 : Formalism.MainNotions.PrimeDegreeVariant.ExactRowOccurrence D)
    (a1 : Formalism.MainNotions.InnerProductFormulaField.adm1 D Z T X) (a2 : Formalism.MainNotions.InnerProductFormulaField.adm2 D Z X) (a3 : ArchimedeanChainApplication D T A X)
    (a4 : Formalism.MainNotions.InnerProductFormulaField.ArchimedeanSignatureMatching D T X) (tg : TieG D X) (a7 : Formalism.MainNotions.InnerProductFormulaField.adm7 D X) (a8 : Formalism.MainNotions.InnerProductFormulaField.adm8 D)
    (a9 : Formalism.MainNotions.InnerProductFormulaField.adm9 D T X) (hI : Rows.IsotInternal D.what₂) (hR : Rows.IsotRank D.what₂) :
    Formalism.MainNotions.InnerProductFormulaField.admitted D Z T A X :=
  lift_hypotheses_of_parts D Z T A X h1 first_lemma_all_clauses hL2 hV h3 a1 a2 a3 a4 tg a7 a8 a9 hI hR
end Formalism.MainNotions.DIV
