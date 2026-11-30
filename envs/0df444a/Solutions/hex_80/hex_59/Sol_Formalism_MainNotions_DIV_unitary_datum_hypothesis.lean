-- Prove2me | solution 1 for Formalism.MainNotions.DIV.unitary_datum_hypothesis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T16:25:43.31213+00:00
-- url     : https://prove2.me/submissions/b7351c51-b09e-499a-adcc-91ad5557842b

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
theorem _root_.solution (D : D7) (Z : DivX D) (G : Formalism.MainNotions.CanonicalTranslateJets.Loc D Z) (T : TieDatG D Z G) :
    Formalism.MainNotions.CanonicalTranslateJets.adm1 D Z G := by
  intro μ j _ h i x
  obtain ⟨F, _, O, ϖ, a, t, J', ρ, hρ, y, e⟩ := T μ j h i x
  unfold Formalism.DoubleCosetMeasures.phiU at e
  split_ifs at e with hc
  · right
    obtain ⟨n, hn, hk⟩ := hρ (Classical.choose hc.1)
    refine ⟨n, hn, D.what₂.embLL.injective ?_⟩
    rw [map_pow, e, map_one, ← Units.val_pow_eq_pow_val, hk, Units.val_one]
  · left
    exact D.what₂.embLL.injective (by rw [e, map_zero])
end Formalism.MainNotions.DIV
