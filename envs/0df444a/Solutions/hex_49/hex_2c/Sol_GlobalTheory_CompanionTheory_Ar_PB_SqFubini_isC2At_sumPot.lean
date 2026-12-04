-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.SqFubini.isC2At_sumPot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T03:08:03.696991+00:00
-- url     : https://prove2.me/submissions/cb9c712d-018d-45a2-8173-b7d355e35d30

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_35.hex_65.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_TsgPolyVolPolyCoeffEven
import Definitions.hex_5f.hex_82.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsFibreLocal
import Definitions.hex_39.hex_04.Def_Development_AutomorphicSpectrum_Statements_MetricStatements_AgreementIffGuarded
import Definitions.hex_0d.hex_6a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MongeAmpereSingularTotalMassDegree
import Definitions.hex_f4.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MongeAmpereIntegralMultilinearExpansion
import Definitions.hex_53.hex_0b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_AnalyticSystemRegularityProperties
import Definitions.hex_25.hex_db.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MongeAmpereIntegralParametrizedCover
import Definitions.hex_ae.hex_96.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogSineMongeAmpereIntegralStatement
import Definitions.hex_3a.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SquareParametrizedDensityFormulaStatement
import Definitions.hex_ea.hex_d3.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_AnalyticSquareRegularizedConvergenceStatement
import Definitions.hex_4c.hex_f0.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SquarePolarIntegralIdentity
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_b7.hex_35.Thm_PositivityTheory_Xgp_fib_hess_J_mul
import Theorems.hex_f4.hex_18.Thm_PositivityTheory_Xgp_sq_dens_PH_sum
import Theorems.hex_7e.hex_65.Thm_PositivityTheory_Xgp_sq_dens_PH_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB
open GlobalTheory.CompanionTheory.Ar.PB.SqFubini
namespace GlobalTheory.CompanionTheory.Ar.PB.SqFubini
theorem _root_.solution {e : ℕ} {X : Type} [TopologicalSpace X] (A : FinHolAtlas e X) {σ : Type} [Fintype σ]
    (c : σ → ℝ) (P : σ → LocPot X) (x : X) (h : ∀ a, IsTwiceDifferentiableAt A (P a) x) : IsTwiceDifferentiableAt A (sumPot c P) x := by
  intro j hj
  have : (sumPot c P).φ x ∘ (A.chart j).symm =
      fun y => ∑ a, c a * ((P a).φ x ∘ (A.chart j).symm) y := rfl
  rw [this]
  exact ContDiffAt.sum fun a _ => contDiffAt_const.mul (h a j hj)
end GlobalTheory.CompanionTheory.Ar.PB.SqFubini
