-- Prove2me | solution 1 for Formalism.MainNotions.DIV.kappa_hypothesis_of_sides
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T20:06:57.037202+00:00
-- url     : https://prove2.me/submissions/ce016a90-fc29-403a-88f2-9233a6722e44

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
import Theorems.hex_91.hex_ce.Thm_Formalism_MainNotions_AbsolutelyIrreducibleSpan_sharp_iota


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
theorem _root_.solution (D : D7) (Z : DivX D) {Am : AmbForm D (RowSide.sharp D)} (X : Formalism.MainNotions.AbsolutelyIrreducibleSpan.Loc D Am)
    (hk : ∀ s : D.what₂.LL →+* ℂ, X.kapV (NumberField.InfinitePlace.mk s) = Z.kapR s)
    (h : Formalism.MainNotions.LocalQuadraticParts.PeterssonBoundAllEmbeddings D Z Am) : Formalism.MainNotions.AbsolutelyIrreducibleSpan.AmbientMetricLowerBound D Z X := by
  intro s x q hq hx
  rw [hk s]
  have hq' : Am.jAmb D.what₂.mu0 q ∈ D.what₂.V0 D.what₂.mu0 := hq
  have hx' : D.jEE x = D.what₂.iota D.what₂.mu0 (Am.jAmb D.what₂.mu0 q) := by
    rw [← Formalism.MainNotions.AbsolutelyIrreducibleSpan.sharp_iota]
    exact hx
  have e : Formalism.MainNotions.AbsolutelyIrreducibleSpan.qnAt D (V := Formalism.MainNotions.AbsolutelyIrreducibleSpan.Lev.sharp D) Am (NumberField.InfinitePlace.mk s) q =
      Formalism.MainNotions.LocalQuadraticParts.qn Am (NumberField.InfinitePlace.mk s) q := by
    rfl
  rw [e]
  exact h s x q hq' hx'
end Formalism.MainNotions.DIV
