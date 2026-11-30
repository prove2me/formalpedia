-- Prove2me | solution 1 for LevelTowerAlt.Charts.exists_eps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T16:51:30.532047+00:00
-- url     : https://prove2.me/submissions/fa8bf281-7794-4c23-87ca-a386c82e36cc

import Mathlib
import Definitions.hex_04.hex_2b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_PotentialsBoundedRegSettingEqReference
import Definitions.hex_cf.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_BoundedStatements
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_8c.hex_86.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ChartLocalAnalyticTrivializationStatement
import Definitions.hex_21.hex_8d.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_ContinuousAtOfHolo
import Definitions.hex_ce.hex_97.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_ExistsPotentialCharts
import Theorems.hex_bd.hex_b1.Thm_GroundTheory_Arith_Toric_LowerBound_mono
import Theorems.hex_d8.hex_94.Thm_ReciprocityTheory_CA_ModDepthGE_mono


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open LevelTowerAlt LevelTowerAlt.Charts
open Filter Topology Metric Set
open ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.LowerBoundFree GlobalTheory.CompanionTheory.Ar.Cusp
open ReciprocityTheory.AnForm.M (FinHolAtlas IsCompatChart LocPot)
open GroundTheory.Heights₂.Heights.Regular (PotentialCharts)
variable {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)] {II : IntersectionSystem} {Ψ : Type} [Fintype Ψ]
  {Ω : Type} [Field Ω] [Algebra ℚ Ω] {W : Ψ → Type} [∀ τ, AddCommGroup (W τ)] [∀ τ, Module Ω (W τ)]
  {D : ComponentData II Ψ K J Ω W} {M : XModel D}
namespace LevelTowerAlt.Charts
theorem _root_.solution {n : ℕ} (t₀ : Fin n → ℂ) {r : ℝ} (hr : 0 < r) :
    ∃ ε : ℝ, 0 < ε ∧ 2 * ε ≤ r ∧ ε ≤ 1 / 4 ∧ ∀ i, t₀ i ≠ 0 → 2 * ε ≤ ‖t₀ i‖ := by
  have h : ∀ b : ℝ, 0 < b → ∀ᶠ ε in 𝓝[>] (0 : ℝ), 2 * ε ≤ b := fun b hb => by
    filter_upwards [Ioo_mem_nhdsGT (half_pos hb)] with ε hε
    linarith [hε.2]
  have h2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i, t₀ i ≠ 0 → 2 * ε ≤ ‖t₀ i‖ := eventually_all.2 fun i => by
    by_cases hi : t₀ i = 0
    · exact Eventually.of_forall fun _ h0 => absurd hi h0
    · exact (h _ (norm_pos_iff.2 hi)).mono fun _ h1 _ => h1
  obtain ⟨ε, ⟨⟨h1, h3⟩, h4⟩, h5⟩ := ((((h r hr).and (h (1 / 2) (by norm_num))).and h2).and self_mem_nhdsWithin).exists
  exact ⟨ε, h5, h1, by linarith, h4⟩
end LevelTowerAlt.Charts
