-- Prove2me | solution 1 for PositivityTheory.Xgp.an_conj.tu_avg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T13:39:43.075341+00:00
-- url     : https://prove2.me/submissions/23774e52-ef88-456e-807e-31c7dabb0a68

import Mathlib
import Definitions.hex_8b.hex_9c.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsTwiceDifferentiableAt
import Definitions.hex_19.hex_15.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_CompRightEqZero
import Definitions.hex_1b.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_Antisymmetric_Statements
import Definitions.hex_46.hex_39.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_PullbackStatementHolds
import Definitions.hex_c0.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HolomorphicConjugatePullback
import Definitions.hex_70.hex_8d.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_XAnConj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights
open scoped ComplexOrder
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.an_conj
open scoped ContDiff
variable {e : ℕ} {X : Type} [TopologicalSpace X]
namespace PositivityTheory.Xgp.an_conj
theorem _root_.solution {α F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f g h : ℝ → α → F} {l : α → F} {K : Set α}
    (hf : TendstoUniformlyOn f l (𝓝[>] 0) K) (hg : TendstoUniformlyOn g l (𝓝[>] 0) K)
    (he : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ y ∈ K, h t y = (1 / 2 : ℝ) • (f t y + g t y)) :
    TendstoUniformlyOn h l (𝓝[>] 0) K := by
  rw [Metric.tendstoUniformlyOn_iff] at hf hg ⊢
  intro ε hε
  filter_upwards [hf ε hε, hg ε hε, he] with t h1 h2 h3 y hy
  have e1 := h1 y hy
  have e2 := h2 y hy
  rw [dist_eq_norm] at e1 e2 ⊢
  have : l y - h t y = (1 / 2 : ℝ) • ((l y - f t y) + (l y - g t y)) := by
    rw [h3 y hy]; module
  rw [this, norm_smul]
  have := norm_add_le (l y - f t y) (l y - g t y)
  rw [Real.norm_eq_abs, abs_of_pos (by norm_num)]
  linarith
end PositivityTheory.Xgp.an_conj
