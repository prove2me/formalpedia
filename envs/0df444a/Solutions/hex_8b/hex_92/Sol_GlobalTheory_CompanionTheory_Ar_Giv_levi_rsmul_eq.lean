-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Giv.levi_rsmul_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T11:48:19.710814+00:00
-- url     : https://prove2.me/submissions/a3851163-1576-455f-add3-9e961c1cd8b1

import Mathlib
import Definitions.hex_ba.hex_eb.Def_ReciprocityTheory_AnalyticForms_LeviForms_UnifInt
import Definitions.hex_10.hex_2d.Def_ReciprocityTheory_AnalyticForms_LeviForms_TailBound
import Definitions.hex_f3.hex_fa.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_UIObjects
import Definitions.hex_78.hex_4f.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PGreenMassZero
import Definitions.hex_4f.hex_b6.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FixedMemberBase
import Definitions.hex_a8.hex_90.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_CompChartEventuallyEq
import Definitions.hex_7c.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BdryIsAnalyticSubsetInteriorEmpty
import Definitions.hex_ad.hex_6f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_UniformRestrictionStatementHoldsStatement
import Definitions.hex_c4.hex_c4.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_UniformEnergyBoundOfSectionStatement
import Definitions.hex_ac.hex_f8.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MixedMeasureConvergenceSnc
import Theorems.hex_51.hex_58.Thm_P2M_ReciprocityTheory_AnForm_P_TailChernBound_levi_smul__935fdb474426
import Theorems.hex_d3.hex_19.Thm_ReciprocityTheory_AnForm_M_potential_contDiffAt_chart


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
open GroundTheory.Heights₂.Heights.AnalyticLimit (UIData KaehlerForm TailLogBound greenEp secNorm potForm
  mixedForms restForms restrictForms curForms IsSmoothPotForm IsBoundedPotForm)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Regular (ell errE)
variable {e : ℕ} {X : Type} [TopologicalSpace X]
namespace GlobalTheory.CompanionTheory.Ar.Giv
theorem _root_.solution (A : FinHolAtlas e X) (Θ : LocPot X) (hΘ : IsPotential A Θ) (c : ℝ) (x : X)
    (j : Fin A.n) {y : Fin e → ℂ} (hy : y ∈ (A.chart j).target)
    (h : (A.chart j).symm y ∈ Θ.U x) (w : Fin e → ℂ) :
    levi ((Θ.rsmul c).φ x ∘ (A.chart j).symm) y w = c * levi (Θ.φ x ∘ (A.chart j).symm) y w := by
  have hC := potential_contDiffAt_chart hΘ x j hy h
  exact TailChernBound.levi_smul' c hC w
end GlobalTheory.CompanionTheory.Ar.Giv
