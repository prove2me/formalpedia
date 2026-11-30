-- Prove2me | solution 1 for LevelTowerAlt.exists_bumps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T14:59:45.948501+00:00
-- url     : https://prove2.me/submissions/cd86b4fb-61d6-4e3c-b0de-46eea0eb29da

import Mathlib
import Definitions.hex_04.hex_2b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_PotentialsBoundedRegSettingEqReference
import Definitions.hex_cf.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_BoundedStatements
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_e7.hex_38.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_PCutoffs
import Definitions.hex_d0.hex_62.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_ExistsConjInvariantMollifier
import Definitions.hex_44.hex_79.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_SymmetricChartsCutoffFamily
import Theorems.hex_81.hex_54.Thm_P2M_GroundTheory_Heights__Heights_Regular_PotentialCharts_mid_subset_source_96b409876f03
import Theorems.hex_2f.hex_69.Thm_P2M_GroundTheory_Heights__Heights_Regular_exists_smooth_bump_of_isCompact_d659e4202a0f
import Theorems.hex_15.hex_29.Thm_ReciprocityTheory_AnForm_A_PshMean_isOpen_inter_preimage
import Theorems.hex_e6.hex_73.Thm_ReciprocityTheory_AnForm_M_PLAux_chartPush_eq_zero
import Theorems.hex_0e.hex_69.Thm_ReciprocityTheory_AnForm_M_PLAux_contDiffOn_compat
import Theorems.hex_6f.hex_83.Thm_ReciprocityTheory_AnForm_M_PLAux_isCompact_symm_image
import Theorems.hex_36.hex_a8.Thm_ReciprocityTheory_AnForm_M_PLAux_smooth_chartPush
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights.LowerBoundFree GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp
open ReciprocityTheory.AnForm (levi)
open LevelTowerAlt
open Set GroundTheory.Heights₂.Heights.Regular
open ReciprocityTheory.AnForm.M (FinHolAtlas IsCompatChart)
open ReciprocityTheory.AnForm.M.PLAux (chartPush chartPush_eq_zero isCompact_symm_image smooth_chartPush contDiffOn_compat)
open scoped ContDiff
namespace LevelTowerAlt
theorem _root_.solution {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] {D : ℕ} {A : FinHolAtlas D X}
    (P : PotentialCharts A) (j : Fin P.N) : ∃ g : (Fin D → ℂ) → ℝ, ContDiff ℝ ∞ g ∧ (∀ y, 0 ≤ g y ∧ g y ≤ 1) ∧
      (∀ y ∈ P.chart j '' closure (P.inner j), g y = 1) ∧ IsCompact (tsupport g) ∧
      tsupport g ⊆ P.chartMid j := by
  have hcl : closure (P.inner j) ⊆ (P.chart j).source :=
    (P.closure_inner j).trans (P.mid_subset_source j)
  refine exists_smooth_bump_of_isCompact
    (isClosed_closure.isCompact.image_of_continuousOn ((P.chart j).continuousOn.mono hcl))
    ((P.chart j).continuousOn_symm.isOpen_inter_preimage (P.chart j).open_target
      (P.isOpen_mid j)) ?_
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨(P.chart j).map_source (hcl hx), by
    rw [mem_preimage, (P.chart j).left_inv (hcl hx)]; exact P.closure_inner j hx⟩
end LevelTowerAlt
