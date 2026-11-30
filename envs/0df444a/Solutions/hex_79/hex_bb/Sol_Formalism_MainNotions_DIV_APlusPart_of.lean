-- Prove2me | solution 1 for Formalism.MainNotions.DIV.APlusPart_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T19:47:21.211659+00:00
-- url     : https://prove2.me/submissions/448a1821-ba87-4cc3-8d01-36ac1f72a579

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
import Theorems.hex_13.hex_65.Thm_Formalism_BasicNotions_DV_aPlusQ_int
import Theorems.hex_dd.hex_da.Thm_Formalism_BasicNotions_DV_aPlusQ_last
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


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
theorem _root_.solution (D : D7) (j : ℕ) (h1 : 1 ≤ j) (h2 : j ≤ D.R.m)
    (hdec : ∀ τ i i', i ≤ i' → i' < (D.R.sigW j).1 → DV.aPlus D j τ i' ≤ DV.aPlus D j τ i) : APlusPart D j := by
  intro τ
  choose zz hz using fun i => DV.aPlusQ_int D j τ i
  have hR : ∀ i, DV.aPlus D j τ i = ((zz i : ℤ) : ℝ) := fun i => by
    unfold DV.aPlus
    rw [hz i]
    norm_cast
  have hp : (D.R.sigW j).1 = D.R.k + j - 1 := rfl
  have hk := D.R.m_add_three_le_k
  have hlast : (1 : ℝ) ≤ DV.aPlus D j τ (D.R.k + j - 1 - 1) := by
    have := DV.aPlusQ_last D j h1 h2 τ
    unfold DV.aPlus
    exact_mod_cast this
  have hpos : ∀ i < (D.R.sigW j).1, 0 ≤ zz i := by
    intro i hi
    have h := hdec τ i (D.R.k + j - 1 - 1) (by rw [hp] at hi; omega) (by rw [hp]; omega)
    have h' : (1 : ℝ) ≤ ((zz i : ℤ) : ℝ) := by rw [← hR]; linarith
    have h'' : (1 : ℤ) ≤ zz i := by exact_mod_cast h'
    omega
  refine ⟨fun i => (zz i).toNat, fun i hi => ?_, fun i l hil hl => ?_⟩
  · rw [hR]
    have := Int.toNat_of_nonneg (hpos i hi)
    exact_mod_cast this.symm
  · have h := hdec τ i l hil.le hl
    rw [hR, hR] at h
    have h' : zz l ≤ zz i := by exact_mod_cast h
    exact Int.toNat_le_toNat h'
end Formalism.MainNotions.DIV
