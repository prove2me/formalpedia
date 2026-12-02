-- Prove2me | solution 1 for LevelTowerAlt.contDiffAt_smoothOn_proj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T18:25:38.833826+00:00
-- url     : https://prove2.me/submissions/5e2e2a0c-5131-40b6-8827-3f48aca2a147

import Mathlib
import Definitions.hex_04.hex_2b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_PotentialsBoundedRegSettingEqReference
import Definitions.hex_cf.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_BoundedStatements
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_8c.hex_86.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ChartLocalAnalyticTrivializationStatement
import Definitions.hex_d1.hex_90.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PHoloInjDerivInj
import Definitions.hex_19.hex_2d.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PVertFactorSmooth
import Definitions.hex_77.hex_2e.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_GlueCharts
import Definitions.hex_89.hex_a2.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_ContDiffAtSmoothOnProj
import Theorems.hex_57.hex_98.Thm_LevelTowerAlt_compat_atlas
import Theorems.hex_8e.hex_4e.Thm_LevelTowerAlt_analyticAt_proj
import Theorems.hex_e9.hex_fd.Thm_LevelTowerAlt_comp_proj_eventuallyEq
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_2f.hex_81.Thm_P2M_GroundTheory_Heights__Heights_Regular_analyticAt_comp_symm_of_holoOn_7994d19dece0
import Theorems.hex_f4.hex_5c.Thm_P2M_GroundTheory_Heights__Heights_Regular_contDiffAt_comp_symm_of_smoothOn_ea30a6a65011
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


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
theorem _root_.solution {U : Set M.Xc} (hUo : IsOpen U) {G : M.Xc → ℝ} (hG : M.atlas.SmoothOn U G)
    {m : ℕ} {g : (Fin m → ℂ) → (Σ k, J k) → ℂ} {u : Fin m → ℂ} (hg : AnalyticAt ℂ g u)
    (hm : ∀ᶠ v in 𝓝 u, g v ∈ mcPts (mCoordIdeal D.y)) (hU : M.proj (g u) ∈ U) :
    ContDiffAt ℝ ∞ (fun v => G (M.proj (g v))) u := by
  obtain ⟨j, hj⟩ := M.atlas.cover (M.proj (g u))
  have h : AnalyticAt ℝ (fun v => M.atlas.chart j (M.proj (g v))) u :=
    (analyticAt_proj D M (compat_atlas _ j) hg hm hj).restrictScalars
  exact (ContDiffAt.comp (f := fun v => M.atlas.chart j (M.proj (g v))) u
    (contDiffAt_comp_symm_of_smoothOn (compat_atlas _ j) hUo hG hU hj) h.contDiffAt).congr_of_eventuallyEq
    (comp_proj_eventuallyEq D M G _ hg.continuousAt hm hj).symm
end LevelTowerAlt
