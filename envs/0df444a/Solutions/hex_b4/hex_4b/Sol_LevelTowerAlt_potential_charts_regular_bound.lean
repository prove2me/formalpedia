-- Prove2me | solution 1 for LevelTowerAlt.potential_charts_regular_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T16:58:52.67014+00:00
-- url     : https://prove2.me/submissions/6f5632de-a445-46ff-980e-aa069188d6a4

import Mathlib
import Definitions.hex_04.hex_2b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_PotentialsBoundedRegSettingEqReference
import Definitions.hex_cf.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_BoundedStatements
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_81.hex_be.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_LimsupAddTendsto
import Definitions.hex_8c.hex_86.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ChartLocalAnalyticTrivializationStatement
import Definitions.hex_f4.hex_00.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_PotentialChartsRegularBound
import Theorems.hex_87.hex_8e.Thm_LevelTowerAlt_Bdd_proj_mem_Yo
import Theorems.hex_55.hex_a2.Thm_LevelTowerAlt_Bdd_relative_weight_projection
import Theorems.hex_a0.hex_29.Thm_LevelTowerAlt_Bdd_relative_weight_bounded
import Theorems.hex_eb.hex_7f.Thm_LevelTowerAlt_Bdd_symm_mem_Yo
import Theorems.hex_d4.hex_b6.Thm_LevelTowerAlt_Bdd_chart_local
import Theorems.hex_f1.hex_b3.Thm_LevelTowerAlt_Bdd_map_nhds_Yo
import Theorems.hex_9c.hex_2a.Thm_LevelTowerAlt_Bdd_ph_conj
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_d0.hex_b6.Thm_GlobalTheory_T_plurisubharmonic_local
import Theorems.hex_97.hex_fd.Thm_LevelTowerAlt_Bdd_abs_limsup_le
import Theorems.hex_ec.hex_00.Thm_LevelTowerAlt_Bdd_isPsh_ext
import Theorems.hex_81.hex_54.Thm_P2M_GroundTheory_Heights__Heights_Regular_PotentialCharts_mid_subset_source_96b409876f03
import Theorems.hex_c6.hex_18.Thm_P2M_GroundTheory_Heights__Heights_Regular_RegChartData_symm_mem_Yo_ad344fcd4555
import Theorems.hex_38.hex_2d.Thm_ReciprocityTheory_AnForm_A_PlurisubharmonicExtension_coordDiv_closed
import Theorems.hex_2d.hex_b6.Thm_ReciprocityTheory_AnForm_A_PlurisubharmonicExtension_nebot_diff
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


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
open LevelTowerAlt.Bdd
namespace LevelTowerAlt
theorem _root_.solution : ∀ (K : Type) [Fintype K] (J : K → Type) [∀ k, Fintype (J k)] (II : IntersectionSystem) (Ψ : Type) [Fintype Ψ] (Ω : Type) [Field Ω] [Algebra ℚ Ω] (W : Ψ → Type) [∀ τ, AddCommGroup (W τ)] [∀ τ, Module Ω (W τ)] (D : ComponentData II Ψ K J Ω W) (M : XModel D) (ref : HermLine J) (w : ((Σ k, J k) → ℂ) → ℝ) (P : GroundTheory.Heights₂.Heights.Regular.PotentialCharts M.atlas) (S : Fin P.N → Finset (Fin D.n)), IsSmoothHerm ref → ThRef M ref P.th → Adapted M P S → LogHom D ref.a w → ChartPsh D w → ChartCont D w → ChartBdd D w → ∃ B : GroundTheory.Heights₂.Heights.Regular.BoundedPshData M.atlas, B.toPotentialCharts = P ∧ (∀ z ∈ D.Xo ∩ mcPts (mCoordIdeal D.y), B.ph (M.proj z) = w z - Real.log (ref.h z)) ∧ (IsConjInvariantH ref → ConjOff D w → ∀ z ∈ mcPts (mCoordIdeal D.y), B.ph (M.proj (conjVec z)) = B.ph (M.proj z)) := by
  intro K _ J _ II Ψ _ Ω _ _ W _ _ D M ref w P S hr hth hA hL hP hC hB
  obtain ⟨C, hCb⟩ := relative_weight_bounded M P hr hL hB
  have hloc := fun j v (hv : v ∈ (P.chart j).target \ ReciprocityTheory.AnForm.A.coordDiv (S j)) =>
    chart_local M P hth hL hP hC j hv.1 (by
      filter_upwards [((P.chart j).open_target.sdiff (ReciprocityTheory.AnForm.A.PlurisubharmonicExtension.coordDiv_closed _)).mem_nhds hv]
        with u hu
      exact (symm_mem_Yo M P hA j hu.1).2 hu.2)
  refine ⟨{ toPotentialCharts := P, ph := ph M ref w, bdd := ⟨C, fun x => ?_⟩, u_psh := fun j => ?_ }, rfl,
    fun z hz => ?_, fun hr' hO z hz => ph_conj M hL hr' hO hz⟩
  · unfold ph
    split_ifs with h
    · exact hCb x h
    · obtain ⟨j, hj⟩ := P.cover x
      have hx := P.mid_subset_source j (P.inner_subset_mid j hj)
      have h1 := map_nhds_Yo M P hA j ((P.chart j).map_source hx)
      rw [(P.chart j).left_inv hx] at h1
      have := ReciprocityTheory.AnForm.A.PlurisubharmonicExtension.nebot_diff (S := S j) (P.chart j).open_target ((P.chart j).map_source hx)
      have : (𝓝[Yo M] x).NeBot := h1 ▸ inferInstance
      exact abs_limsup_le (eventually_nhdsWithin_of_forall hCb)
  · refine isPsh_ext (P.chart j).open_target (P.target_subset j) (S j)
      (g := fun u => ph0 M ref w ((P.chart j).symm u)) (C := C) (P.q_smooth j).continuousOn
      (fun v hv => hCb _ ((symm_mem_Yo M P hA j hv.1).2 hv.2))
      (fun v hv => (hloc j v hv).1.continuousWithinAt)
      (GlobalTheory.T.plurisubharmonic_local _ _ _ ((P.chart j).open_target.sdiff (ReciprocityTheory.AnForm.A.PlurisubharmonicExtension.coordDiv_closed _))
        fun v hv => (hloc j v hv).2)
      (fun v hv => if_pos ((symm_mem_Yo M P hA j hv.1).2 hv.2)) fun v hv hS => ?_
    show ph M ref w ((P.chart j).symm v) = _
    unfold ph
    rw [if_neg fun h => (symm_mem_Yo M P hA j hv).1 h hS, ← map_nhds_Yo M P hA j hv]
    rfl
  · show ph M ref w (M.proj z) = _
    unfold ph
    rw [if_pos ((proj_mem_Yo M hz.2).2 hz.1.2), relative_weight_projection M hL hz.1]
end LevelTowerAlt
