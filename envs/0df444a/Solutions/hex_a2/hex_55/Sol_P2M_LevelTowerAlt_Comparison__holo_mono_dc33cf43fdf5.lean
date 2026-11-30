-- Prove2me | solution 1 for P2M_LevelTowerAlt_Comparison__holo_mono_dc33cf43fdf5
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T11:21:21.830567+00:00
-- url     : https://prove2.me/submissions/6f555535-da1c-4c2c-8026-3181f9dcb202

import Mathlib
import Definitions.hex_b9.hex_12.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsSncModel
import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
import Definitions.hex_7d.hex_bb.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_DegreeInhab
import Definitions.hex_10.hex_2d.Def_ReciprocityTheory_AnalyticForms_LeviForms_TailBound
import Definitions.hex_f7.hex_22.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRedB
import Definitions.hex_3b.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LeviPullEq
import Definitions.hex_3d.hex_0e.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_ExistsPshPull

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open LevelTowerAlt LevelTowerAlt.Comparison₂
open Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB
variable {e e' : ℕ} {X Z : Type} [TopologicalSpace X] [TopologicalSpace Z] {A : FinHolAtlas e X} {A' : FinHolAtlas e' Z}
namespace LevelTowerAlt.Comparison₂
theorem _root_.solution {U V : Set X} {g : X → ℂ} (h : A.HoloOn U g) (hVU : V ⊆ U) : A.HoloOn V g :=
  fun j => (h j).mono fun _ hy => ⟨hy.1, hVU hy.2⟩
end LevelTowerAlt.Comparison₂
