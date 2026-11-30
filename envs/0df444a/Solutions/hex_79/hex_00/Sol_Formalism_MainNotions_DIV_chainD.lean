-- Prove2me | solution 1 for Formalism.MainNotions.DIV.chainD
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T16:17:59.909829+00:00
-- url     : https://prove2.me/submissions/33a3e845-a817-41a4-aa4d-a396cc66fd42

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
import Theorems.hex_d4.hex_4c.Thm_Formalism_MainNotions_DIV_free_family_of_leaves_and_admissible
import Theorems.hex_d2.hex_e7.Thm_Formalism_MainNotions_DIV_chainD_MI
import Theorems.hex_c5.hex_21.Thm_Formalism_MainNotions_DIV_division_chain_lift_statement
import Theorems.hex_bd.hex_8b.Thm_Formalism_MainNotions_DIV_division_chain_square_statement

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
theorem _root_.solution (A : ProvA) (GF : ∀ x (i : Fm.Ix x), Formalism.MainNotions.product_first_zeroth_parts.Th22 (Fm.D x i))
    (XF19 : ∀ x (hx : Fm.x1 < x) (i : Fm.Ix x), Formalism.MainNotions.ZetaProductPairs.Loc (Fm.D x i) (Fm.ex x hx i).th)
    (XF20 : Formalism.MainNotions.InnerProductFormulaField.LocF Fm)
    {AF : ∀ x (_ : Fm.x1 < x) (i : Fm.Ix x), AmbForm (Fm.D x i) (RowSide.sharp (Fm.D x i))}
    (XF36 : ∀ x (hx : Fm.x1 < x) (i : Fm.Ix x), Formalism.MainNotions.AbsolutelyIrreducibleSpan.Loc (Fm.D x i) (AF x hx i))
    (K : Formalism.MainNotions.AbsolutelyIrreducibleSpan.Consts) (Csz Ksz C Ch Ch' CH : ℝ)
    (S46 : Formalism.MainNotions.SchurIrreducible.IntegralityGoodReduction A) (S19 : Formalism.MainNotions.ZetaProductPairs.ConstantFreeFamily Fm GF XF19) (S19m : Formalism.MainNotions.ZetaProductPairs.MultiplicityOneFamily Fm XF19)
    (twenty_words_le_b : Formalism.MainNotions.InnerProductFormulaField.KudlaFamilyStatement Fm A XF20)
    (S20z : Formalism.MainNotions.InnerProductFormulaField.SizesFamily Csz Ksz Fm A XF20) (WF19 : Formalism.MainNotions.InnerProductFormulaField.LocCF Fm XF19)
    (S20s : Formalism.MainNotions.InnerProductFormulaField.RealConstantFamily Fm XF19 WF19) (a6 : ∀ x (hx : Fm.x1 < x) (i : Fm.Ix x), Formalism.MainNotions.InnerProductFormulaField.RealConstantHypotheses (WF19 x hx i))
    (S36 : Formalism.MainNotions.AbsolutelyIrreducibleSpan.ErrorExponentStatement K C Ch Ch' Fm XF36)
    (S01 : Formalism.MainNotions.PrimeDegreeVariant.KudlaFamilyStatement Fm CH) (YF : Formalism.MainNotions.PrimeDegreeVariant.ProvF Fm) (L01 : Formalism.MainNotions.PrimeDegreeVariant.AdmF Fm YF)
    (locP_compan_le : Formalism.MainNotions.SchurIrreducible.AdmA A)
    (hT : ∀ x (hx : Fm.x1 < x) (i : Fm.Ix x), Formalism.MainNotions.ZetaProductPairs.Tied (XF19 x hx i)) (link_brest_alt₂ : MultiplicityLeavesFamily Fm GF)
    (h5k : ∀ x, Fm.x1 < x → ∀ i : Fm.Ix x, Formalism.MainNotions.ZetaProductPairs.HeckeKernelCommutation (Fm.D x i))
    (hW : ∀ x (hx : Fm.x1 < x) (i : Fm.Ix x), Formalism.MainNotions.ZetaProductPairs.WtHyp (Fm.ex x hx i).th)
    (hR : ∀ x (hx : Fm.x1 < x) (i : Fm.Ix x), Formalism.MainNotions.InnerProductFormulaField.TieRowTyp (Fm.ex x hx i).th)
    (lintegral_lt_top_of_thetaIP_ne : LeafHypothesesFamily Fm A XF20) (hC : 0 ≤ Csz)
    (hS : ∀ x (hx : Fm.x1 < x) (i : Fm.Ix x), Formalism.MainNotions.InnerProductFormulaField.admS (Fm.D x i) (XF20 x hx i) (Fm.L x i) Csz)
    (hLp : ∀ x, Fm.x1 < x → ∀ i : Fm.Ix x, 0 ≤ Formalism.MainNotions.InnerProductFormulaField.Lp (Fm.D x i) (Fm.L x i) ∧
      Formalism.MainNotions.InnerProductFormulaField.Lp (Fm.D x i) (Fm.L x i) ≤ Ksz * (Fm.L x i).La)
    (hsz : ∀ x, Fm.x1 < x → ∀ i : Fm.Ix x,
      3 * Csz * Ksz * ((Fm.D x i).R.f : ℝ) * ((Fm.D x i).R.N (Fm.D x i).R.m : ℝ) ^ 2 * (Fm.L x i).La ≤
        (Fm.L x i).sc.b)
    (hA36 : ∀ x (hx : Fm.x1 < x) (i : Fm.Ix x), (XF36 x hx i).ar = A)
    (locJunk_chart : ∀ x (hx : Fm.x1 < x) (i : Fm.Ix x), SquareLeaves (Fm.D x i) (Fm.L x i) (Fm.X x i) (XF36 x hx i) K) :
    (∀ x (hx : Fm.x1 < x) (i : Fm.Ix x), ConstantFreeMultiplicityItems (Fm.X x i) (XF19 x hx i)) ∧
      (∀ x (hx : Fm.x1 < x) (i : Fm.Ix x), Formalism.MainNotions.InnerProductFormulaField.ArchimedeanFactorNonvanishing (Fm.D x i) (Fm.ex x hx i).th (XF19 x hx i) ∧
        Formalism.MainNotions.ZetaProductPairs.MultiplicityOneExplicit (XF19 x hx i) ∧ RowsMultiplicityClosed (XF19 x hx i)) ∧
      Formalism.MainNotions.InnerProductFormulaField.OrbitValuationBound Fm XF20 ∧
      (∀ x, Fm.x1 < x → ∀ i : Fm.Ix x, Formalism.MainNotions.InnerProductFormulaField.LogEigenvalueLowerBound (Fm.D x i) (Fm.L x i) (3 * Csz * Ksz)) ∧
      Formalism.MainNotions.AbsolutelyIrreducibleSpan.Conclusion1Family Fm XF36 ∧ Formalism.MainNotions.AbsolutelyIrreducibleSpan.Conclusion2Family Fm XF36 C ∧ Formalism.MainNotions.AbsolutelyIrreducibleSpan.Conclusion3Family Fm XF36 Ch Ch' := by
  have hAR : ArchimedeanTheoremFiveParts A := S46 locP_compan_le
  obtain ⟨-, -, -, hV, -, h3, -⟩ := S01 YF L01
  have pF := free_family_of_leaves_and_admissible Fm GF XF19 S19 hT link_brest_alt₂ h5k
  have pMI := chainD_MI Fm XF19 CH (fun x hx i => (pF x hx i).2.2.2.2.1) WF19 S20s a6 S19m
    (fun x hx i => (S19 x hx i).2.2.2.2.2.2.2.1) (fun x hx i => (S19 x hx i).2.2.2.2.2.2.2.2)
  obtain ⟨p20, p6⟩ := division_chain_lift_statement Fm A XF20 Csz Ksz CH hAR.1 (fun x hx i => ⟨(pF x hx i).2.1, (pF x hx i).2.2.1⟩) twenty_words_le_b S20z
    hV h3 hW hR lintegral_lt_top_of_thetaIP_ne hC hS hLp
  exact ⟨pF, pMI, p20, p6, division_chain_square_statement Fm A XF20 XF36 K _ C Ch Ch' S36 hAR p20 p6 hsz hA36 locJunk_chart⟩
end Formalism.MainNotions.DIV
