-- Prove2me | solution 1 for Formalism.MainNotions.DIV.division_chain_square_statement
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T21:47:28.623467+00:00
-- url     : https://prove2.me/submissions/1ad4b229-7caa-417e-b1f3-094495ecc5c1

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
import Theorems.hex_ac.hex_d7.Thm_Formalism_MainNotions_DIV_lambda_lower_bound_family
import Theorems.hex_21.hex_ab.Thm_Formalism_MainNotions_DIV_row_level_data_family
import Theorems.hex_82.hex_e4.Thm_Formalism_MainNotions_DIV_admissible_family_of_local_data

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
variable {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps)
namespace Formalism.MainNotions.DIV
theorem _root_.solution (A : ProvA) (XF20 : Formalism.MainNotions.InnerProductFormulaField.LocF Fm)
    {AF : ∀ x (_ : Fm.x1 < x) (i : Fm.Ix x), AmbForm (Fm.D x i) (RowSide.sharp (Fm.D x i))}
    (XF36 : ∀ x (hx : Fm.x1 < x) (i : Fm.Ix x), Formalism.MainNotions.AbsolutelyIrreducibleSpan.Loc (Fm.D x i) (AF x hx i))
    (K : Formalism.MainNotions.AbsolutelyIrreducibleSpan.Consts) (Cl C Ch Ch' : ℝ) (S36 : Formalism.MainNotions.AbsolutelyIrreducibleSpan.ErrorExponentStatement K C Ch Ch' Fm XF36)
    (hAR : ArchimedeanTheoremFiveParts A) (p20 : Formalism.MainNotions.InnerProductFormulaField.OrbitValuationBound Fm XF20)
    (p6 : ∀ x, Fm.x1 < x → ∀ i : Fm.Ix x, Formalism.MainNotions.InnerProductFormulaField.LogEigenvalueLowerBound (Fm.D x i) (Fm.L x i) Cl)
    (hsz : ∀ x, Fm.x1 < x → ∀ i : Fm.Ix x,
      Cl * ((Fm.D x i).R.f : ℝ) * ((Fm.D x i).R.N (Fm.D x i).R.m : ℝ) ^ 2 * (Fm.L x i).La ≤ (Fm.L x i).sc.b)
    (hA36 : ∀ x (hx : Fm.x1 < x) (i : Fm.Ix x), (XF36 x hx i).ar = A)
    (locJunk_chart : ∀ x (hx : Fm.x1 < x) (i : Fm.Ix x), SquareLeaves (Fm.D x i) (Fm.L x i) (Fm.X x i) (XF36 x hx i) K) :
    Formalism.MainNotions.AbsolutelyIrreducibleSpan.Conclusion1Family Fm XF36 ∧ Formalism.MainNotions.AbsolutelyIrreducibleSpan.Conclusion2Family Fm XF36 C ∧ Formalism.MainNotions.AbsolutelyIrreducibleSpan.Conclusion3Family Fm XF36 Ch Ch' := by
  have hb := lambda_lower_bound_family Fm XF20 Cl p20 p6 (fun x _ i => sumHkP_nonneg_rec (Fm.D x i)) hsz
  exact S36 (admissible_family_of_local_data Fm XF36 K A hA36 hAR (row_level_data_family Fm XF20 p20 hb) locJunk_chart)
end Formalism.MainNotions.DIV
