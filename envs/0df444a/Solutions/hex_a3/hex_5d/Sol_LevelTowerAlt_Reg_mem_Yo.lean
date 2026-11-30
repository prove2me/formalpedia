-- Prove2me | solution 1 for LevelTowerAlt.Reg.mem_Yo
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T17:19:20.273236+00:00
-- url     : https://prove2.me/submissions/95429bd4-2311-4148-bd91-0abb42e31681

import Mathlib
import Definitions.hex_04.hex_2b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_PotentialsBoundedRegSettingEqReference
import Definitions.hex_cf.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_BoundedStatements
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_48.hex_f0.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_PMaxOscillation
import Definitions.hex_4c.hex_af.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_PMollifierLowerBound
import Definitions.hex_0f.hex_7e.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_PChartComparison
import Definitions.hex_d9.hex_84.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_PPolyMaxLowerBound
import Definitions.hex_ab.hex_b3.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_PTruncPsh
import Definitions.hex_e9.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_PTruncTransfer
import Definitions.hex_e7.hex_38.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_PCutoffs
import Definitions.hex_16.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsSmoothConjInvariantMetricStatement
import Definitions.hex_63.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsPotentialChartsWithRadiiStatement
import Definitions.hex_20.hex_ff.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HodgeMetricFramePropertiesStatement
import Definitions.hex_eb.hex_83.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HodgePotentialSmoothOffBoundaryStatement
import Definitions.hex_fb.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsPotentialFromSncChartsStatement
import Definitions.hex_5c.hex_5f.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_ExpLeLogR
import Definitions.hex_7f.hex_dc.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_ExistsTiedRegularSetting
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open LevelTowerAlt LevelTowerAlt.Reg
open Filter Topology Metric
open ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.LowerBoundFree GlobalTheory.CompanionTheory.Ar.Cusp
open GroundTheory.Heights₂.Heights.Regular
open ReciprocityTheory.AnForm.A (IsPsh coordDiv)
open scoped ContDiff
variable {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)] {II : IntersectionSystem} {Ψ : Type} [Fintype Ψ]
  {Ω : Type} [Field Ω] [Algebra ℚ Ω] {W : Ψ → Type} [∀ τ, AddCommGroup (W τ)] [∀ τ, Module Ω (W τ)]
  {D : ComponentData II Ψ K J Ω W}
namespace LevelTowerAlt.Reg
theorem _root_.solution {M : XModel D} {z : (Σ k, J k) → ℂ} (hz : z ∈ mcPts (mCoordIdeal D.y)) :
    (∃ z' ∈ D.Xo, M.proj z' = M.proj z) ↔ z ∉ D.Bd := by
  refine ⟨?_, fun h => ⟨z, ⟨hz, h⟩, rfl⟩⟩
  rintro ⟨z', hz', e⟩ hB
  obtain ⟨c, hc, rfl⟩ := (M.fibre z hz z' hz'.1).1 e.symm
  exact hz'.2 (D.bd_torus z hB c hc)
end LevelTowerAlt.Reg
