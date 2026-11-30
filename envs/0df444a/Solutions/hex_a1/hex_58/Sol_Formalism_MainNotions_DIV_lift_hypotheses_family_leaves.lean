-- Prove2me | solution 1 for Formalism.MainNotions.DIV.lift_hypotheses_family_leaves
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T20:25:57.238272+00:00
-- url     : https://prove2.me/submissions/19176749-ed42-4b5e-9df6-8e01107bfbfd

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
import Theorems.hex_ed.hex_6f.Thm_Formalism_MainNotions_DIV_second_lemma_hypothesis_same
import Theorems.hex_11.hex_c2.Thm_Formalism_MainNotions_DIV_parahoric_index_hypothesis
import Theorems.hex_d0.hex_6f.Thm_Formalism_MainNotions_DIV_archimedean_hypothesis_of_parts
import Theorems.hex_8a.hex_ea.Thm_Formalism_MainNotions_DIV_transfer_hypothesis_of_isotypic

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
theorem _root_.solution (A : ProvA)
    (XF : Formalism.MainNotions.InnerProductFormulaField.LocF Fm) (h1 : Formalism.MainNotions.SchurIrreducible.ArchimedeanRallisFirst A)
    (h19 : ∀ x, Fm.x1 < x → ∀ i : Fm.Ix x, Formalism.MainNotions.ZetaProductPairs.L1 ∧ Formalism.MainNotions.ZetaProductPairs.L2 (Fm.X x i))
    (hV : Formalism.MainNotions.PrimeDegreeVariant.familyThetaUpInV0 Fm) (h3 : Formalism.MainNotions.PrimeDegreeVariant.familyExactRowOccurrence Fm)
    (hL : LeafHypothesesFamily Fm A XF) : Formalism.MainNotions.InnerProductFormulaField.AdmF Fm A XF := by
  intro x hx i
  obtain ⟨a1, a2, a3, a4, tg, a7, a8, a9, hI, hR⟩ := hL x hx i
  exact ⟨a1, a2, archimedean_hypothesis_of_parts _ _ _ _ h1 a3, a4, parahoric_index_hypothesis _ _ tg (h19 x hx i).1.2.1,
    second_lemma_hypothesis_same _ _ (h19 x hx i).2, a7, a8, a9, hV x hx i, transfer_hypothesis_of_isotypic _ hI hR (h3 x hx i)⟩
end Formalism.MainNotions.DIV
