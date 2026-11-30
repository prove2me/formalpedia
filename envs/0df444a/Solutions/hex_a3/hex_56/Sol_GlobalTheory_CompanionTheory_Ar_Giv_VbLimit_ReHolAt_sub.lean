-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Giv.VbLimit.ReHolAt.sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T17:15:46.418295+00:00
-- url     : https://prove2.me/submissions/ce811c25-e596-4ffd-b606-e829c31b207d

import Mathlib
import Definitions.hex_45.hex_68.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsStokesLimitTVb
import Definitions.hex_d8.hex_a5.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PNbarLeviChartReg
import Definitions.hex_60.hex_83.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PNbarSmooth
import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
import Definitions.hex_30.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContDiffAtLogNorm
import Definitions.hex_cf.hex_1a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MixedIntegralTendstoOffDivisorStatement
import Definitions.hex_47.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsMeasurableDominatingFunctionStatement
import Definitions.hex_5c.hex_d9.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LocalSectionOfPotentialOnModelStatement
import Definitions.hex_4c.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RegularChartDataPropertiesStatement
import Definitions.hex_a2.hex_51.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LocalHolomorphicSectionOfPotentialStatement
import Definitions.hex_c6.hex_59.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MixedIntegralModelFormulaStatement
import Definitions.hex_63.hex_21.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RegularizedWeightPshAndBoundsStatement
import Definitions.hex_5f.hex_04.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RegularizedWeightTendstoC2Statement
import Definitions.hex_81.hex_62.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_StokesLimitStatementHolds
import Theorems.hex_4e.hex_9d.Thm_GlobalTheory_CompanionTheory_Ar_Giv_VbLimit_ReHolAt_congr
import Theorems.hex_25.hex_e4.Thm_GlobalTheory_CompanionTheory_Ar_Giv_VbLimit_ReHolAt_add
import Theorems.hex_12.hex_7b.Thm_GlobalTheory_CompanionTheory_Ar_Giv_VbLimit_ReHolAt_const_mul
import Theorems.hex_51.hex_29.Thm_GlobalTheory_CompanionTheory_Ar_Giv_Push_DCont_ReHolAt_add
import Theorems.hex_72.hex_1e.Thm_GlobalTheory_CompanionTheory_Ar_Giv_Push_DCont_ReHolAt_congr
import Theorems.hex_af.hex_ba.Thm_GlobalTheory_CompanionTheory_Ar_Giv_Push_DCont_ReHolAt_const_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Giv GlobalTheory.CompanionTheory.Ar.Giv.VbLimit
open MvPolynomial MeasureTheory Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.ChartRestriction.G.Geo
  GroundTheory.Heights₂.Heights.LowerBoundFree
variable {e : ℕ} {X : Type} [TopologicalSpace X]
namespace GlobalTheory.CompanionTheory.Ar.Giv.VbLimit
namespace ReHolAt
theorem _root_.solution {A : FinHolAtlas e X} {f g : X → ℝ} {y₀ : X} (hf : ReHolAt A f y₀)
    (hg : ReHolAt A g y₀) : ReHolAt A (fun y => f y - g y) y₀ := by
  refine (hf.add (hg.const_mul (-1))).congr (Eventually.of_forall fun y => ?_)
  show f y - g y = f y + -1 * g y
  ring
end ReHolAt
end GlobalTheory.CompanionTheory.Ar.Giv.VbLimit
