-- Prove2me | solution 1 for LevelTowerAlt.analyticAt_proj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T18:17:56.791728+00:00
-- url     : https://prove2.me/submissions/2fd811e7-cb6e-47d9-b41d-e7298f3fe2e3

import Mathlib
import Definitions.hex_04.hex_2b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_PotentialsBoundedRegSettingEqReference
import Definitions.hex_cf.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_BoundedStatements
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_8c.hex_86.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ChartLocalAnalyticTrivializationStatement
import Definitions.hex_d1.hex_90.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PHoloInjDerivInj
import Definitions.hex_19.hex_2d.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PVertFactorSmooth
import Definitions.hex_77.hex_2e.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_GlueCharts
import Definitions.hex_89.hex_a2.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_ContDiffAtSmoothOnProj
import Theorems.hex_05.hex_a5.Thm_LevelTowerAlt_analyticAt_proj_gen
import Theorems.hex_b7.hex_a3.Thm_GlobalTheory_T_chart_local_analytic_trivialization
import Theorems.hex_2f.hex_81.Thm_P2M_GroundTheory_Heights__Heights_Regular_analyticAt_comp_symm_of_holoOn_7994d19dece0
import Theorems.hex_f4.hex_5c.Thm_P2M_GroundTheory_Heights__Heights_Regular_contDiffAt_comp_symm_of_smoothOn_ea30a6a65011


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology Metric
open scoped ContDiff
open ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.LowerBoundFree
open ReciprocityTheory.AnForm.M (FinHolAtlas IsCompatChart)
open GroundTheory.Heights₂.Heights.Regular (analyticAt_comp_symm_of_holoOn contDiffAt_comp_symm_of_smoothOn)
open LevelTowerAlt
variable {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)] {II : IntersectionSystem} {Ψ : Type} [Fintype Ψ]
  {Ω : Type} [Field Ω] [Algebra ℚ Ω] {W : Ψ → Type} [∀ τ, AddCommGroup (W τ)] [∀ τ, Module Ω (W τ)]
  (D : ComponentData II Ψ K J Ω W) (M : XModel D)
namespace LevelTowerAlt
theorem _root_.solution {e : OpenPartialHomeomorph M.Xc (Fin D.n → ℂ)} (he : IsCompatChart M.atlas e)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {g : E → (Σ k, J k) → ℂ} {u : E} (hg : AnalyticAt ℂ g u)
    (hm : ∀ᶠ v in 𝓝 u, g v ∈ mcPts (mCoordIdeal D.y)) (hsrc : M.proj (g u) ∈ e.source) :
    AnalyticAt ℂ (fun v => e (M.proj (g v))) u := by
  obtain ⟨a, t, ht, c, hc, hgu⟩ := D.chart_cover _ hm.self_of_nhds
  have ht' : t ∈ ball (0 : Fin (Fintype.card Ψ * D.j * (D.N - D.j)) → ℂ) 1 :=
    mem_ball_zero_iff.2 (ht.trans_lt (by norm_num))
  exact analyticAt_proj_gen (n := D.n) D.arith.2.1.2.1 M (D.chart a) he ht' (GlobalTheory.T.chart_local_analytic_trivialization K J II Ψ Ω W D a t ht')
    hg hm hsrc hc hgu
end LevelTowerAlt
