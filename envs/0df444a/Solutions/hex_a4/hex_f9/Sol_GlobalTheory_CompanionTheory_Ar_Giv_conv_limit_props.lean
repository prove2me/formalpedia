-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Giv.conv_limit_props
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T09:49:06.163275+00:00
-- url     : https://prove2.me/submissions/84bf2998-07e5-4889-a7ac-66f4b99f29b8

import Mathlib
import Definitions.hex_bd.hex_4f.Def_ReciprocityTheory_AnalyticForms_LeviForms_IsRegFamilyInhabitStatement
import Definitions.hex_fb.hex_a6.Def_ReciprocityTheory_AnalyticForms_LeviForms_ConvExpandStatement
import Definitions.hex_3c.hex_fa.Def_ReciprocityTheory_AnalyticForms_LeviForms_TailCut
import Definitions.hex_43.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_CompactPartIntegralsTendsto
import Definitions.hex_b1.hex_56.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LocDensAddOfFunContinuousOn
import Definitions.hex_07.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsCompactRWSublevel
import Definitions.hex_85.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MaMeasureEqOfConst
import Definitions.hex_a7.hex_04.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_TailBoundStatementHolds
import Definitions.hex_bb.hex_90.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MixedEnergyRegularizationBoundStatement
import Definitions.hex_e8.hex_a1.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ConvergenceStatementHolds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Metric Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.AnForm.M.FinHolAtlas
open scoped ContDiff
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Giv
namespace GlobalTheory.CompanionTheory.Ar.Giv
theorem _root_.solution {X : Type} [TopologicalSpace X] (U : Set X) (g : X → ℝ) (gT : ℝ → X → ℝ)
    (b : X → ℝ) (hc : ∀ t, ContinuousOn (gT t) U) (hb : ∀ t y, y ∈ U → |gT t y| ≤ b y)
    (hl : TendstoLocallyUniformlyOn gT g (𝓝[>] 0) U) :
    ContinuousOn g U ∧ ∀ y ∈ U, |g y| ≤ b y := by
  refine ⟨hl.continuousOn (Frequently.of_forall hc), fun y hy => ?_⟩
  have ht : Tendsto (fun t => gT t y) (𝓝[>] 0) (𝓝 (g y)) := hl.tendsto_at hy
  exact le_of_tendsto ht.abs (Eventually.of_forall fun t => hb t y hy)
end GlobalTheory.CompanionTheory.Ar.Giv
