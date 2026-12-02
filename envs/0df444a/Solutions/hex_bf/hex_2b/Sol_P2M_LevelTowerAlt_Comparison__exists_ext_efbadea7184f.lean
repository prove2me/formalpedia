-- Prove2me | solution 1 for P2M_LevelTowerAlt_Comparison__exists_ext_efbadea7184f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T18:09:07.179813+00:00
-- url     : https://prove2.me/submissions/cff92c25-6235-47c2-894f-125f8c6866a7

import Definitions.hex_4a.hex_44.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_LevelFree
import Definitions.hex_3d.hex_0e.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_ExistsPshPull
import Definitions.hex_8c.hex_86.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ChartLocalAnalyticTrivializationStatement
import Definitions.hex_c0.hex_81.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ProjectionOfChartAnalyticStatement
import Definitions.hex_8f.hex_14.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_VerticalFactorSmoothHermitianMetricStatement
import Definitions.hex_eb.hex_83.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HodgePotentialSmoothOffBoundaryStatement
import Definitions.hex_63.hex_21.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RegularizedWeightPshAndBoundsStatement
import Definitions.hex_c0.hex_67.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsPositivePotentialDominatingStatement
import Definitions.hex_5f.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LocalSectionVerticalFactorStatement
import Definitions.hex_cd.hex_48.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RegularizedHodgeMetricSmoothStatement
import Definitions.hex_c0.hex_91.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_VerticalHodgeMetricLogFormulaStatement
import Definitions.hex_0f.hex_69.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_BlockPullbackHermLineStatement
import Definitions.hex_d0.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_HermitianCombinationSmoothConjStatement
import Definitions.hex_e3.hex_e1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridgeB
import Definitions.hex_f1.hex_c8.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_HoloMapProj
import Theorems.hex_93.hex_ad.Thm_P2M_LevelTowerAlt_Comparison__proj_eq_c9bf6ece50c8
import Theorems.hex_14.hex_2a.Thm_P2M_LevelTowerAlt_Comparison__bd_orbit_2d9eb85f1070
import Theorems.hex_5d.hex_c2.Thm_P2M_LevelTowerAlt_Comparison__contOn_Xo_de6d1873b78c
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_61.hex_19.Thm_GlobalTheory_HasQExpansion_tendsto
import Theorems.hex_bd.hex_b1.Thm_GroundTheory_Arith_Toric_LowerBound_mono
import Theorems.hex_c5.hex_2b.Thm_P2M_LevelTowerAlt_Comparison__LocRe_comp_90ea750aef87
import Theorems.hex_e2.hex_c2.Thm_P2M_LevelTowerAlt_Comparison__log_diff_orbit_81412e7249cc
import Theorems.hex_d8.hex_94.Thm_ReciprocityTheory_CA_ModDepthGE_mono
import Theorems.hex_be.hex_bf.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_mono
import Theorems.hex_f5.hex_db.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_mono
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
open Filter Topology ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.LowerBoundFree GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp
open ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4 ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P GlobalTheory.CompanionTheory.Ar.Cmp
noncomputable section
open LevelTowerAlt LevelTowerAlt.Comparison₂
variable {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)]
variable {II : IntersectionSystem} {Ψ : Type} [Fintype Ψ] {Ω : Type} [Field Ω] [Algebra ℚ Ω] {W : Ψ → Type}
  [∀ τ, AddCommGroup (W τ)] [∀ τ, Module Ω (W τ)] (D : ComponentData II Ψ K J Ω W)
namespace LevelTowerAlt.Comparison₂
theorem _root_.solution (Hd : HodgeData D) (M : XModel D) (S : LogLogRegularisationSetting M D.Xo (muLine Hd)) :
    ∃ (V : Set M.Xc) (g : M.Xc → ℝ), IsOpen V ∧ ContinuousOn g V ∧ (∀ x ∈ V ∩ S.R.Yo, g x = S.R.ph x) ∧
      ∀ z ∈ mcPts (mCoordIdeal D.y), (z ∉ D.Bd → M.proj z ∈ V) ∧
        g (M.proj z) = Real.log ((muLine Hd).h z) - Real.log (S.ref.h z) := by
  choose r hr hr' using M.surj
  have hg : ∀ z ∈ mcPts (mCoordIdeal D.y), Real.log ((muLine Hd).h (r (M.proj z))) - Real.log (S.ref.h (r (M.proj z))) =
      Real.log ((muLine Hd).h z) - Real.log (S.ref.h z) := fun z hz =>
    log_diff_orbit S.ref_deg.symm hz.1 ((proj_eq M (hr _) hz).1 (hr' _).symm)
  have hV : ∀ z ∈ mcPts (mCoordIdeal D.y), r (M.proj z) ∉ D.Bd ↔ z ∉ D.Bd := fun z hz =>
    not_congr ⟨bd_orbit D ((proj_eq M hz (hr _)).1 (hr' _)), bd_orbit D ((proj_eq M (hr _) hz).1 (hr' _).symm)⟩
  have key : ∀ x, r x ∉ D.Bd → ∃ s : M.Xc → (Σ k, J k) → ℂ, ContinuousAt s x ∧
      ∀ᶠ y in 𝓝 x, s y ∈ D.Xo ∧ M.proj (s y) = y := by
    intro x hx
    obtain ⟨U, hU, hxU, s, hs, hs'⟩ := M.sections x
    have hc : ContinuousAt s x := continuousAt_pi.2 fun p => holo_cont (hs' p) hxU
    refine ⟨s, hc, ?_⟩
    obtain ⟨F, hF, hF'⟩ := isClosed_induced_iff.1 D.bd_closed
    have hm : ∀ z ∈ mcPts (mCoordIdeal D.y), z ∈ F ↔ z ∈ D.Bd := fun z hz => Set.ext_iff.1 hF' ⟨z, hz⟩
    have h1 : s x ∈ Fᶜ := fun h => (hV _ (hs x hxU).1).1 (by rwa [(hs x hxU).2]) ((hm _ (hs x hxU).1).1 h)
    filter_upwards [hU.mem_nhds hxU, hc.eventually_mem (hF.isOpen_compl.mem_nhds h1)] with y hy hy'
    exact ⟨⟨(hs y hy).1, fun h => hy' ((hm _ (hs y hy).1).2 h)⟩, (hs y hy).2⟩
  refine ⟨{x | r x ∉ D.Bd}, fun x => Real.log ((muLine Hd).h (r x)) - Real.log (S.ref.h (r x)), ?_, ?_, ?_,
    fun z hz => ⟨(hV z hz).2, hg z hz⟩⟩
  · refine isOpen_iff_mem_nhds.2 fun x hx => ?_
    obtain ⟨s, -, hs⟩ := key x hx
    filter_upwards [hs] with y hy
    have := (hV _ hy.1.1).2 hy.1.2
    rwa [hy.2] at this
  · intro x hx
    obtain ⟨s, hc, hs⟩ := key x hx
    have h1 := (contOn_Xo D Hd S.ref S.ref_deg.symm S.ref_smooth _ hs.self_of_nhds.1).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨hc.tendsto, hs.mono fun y hy => hy.1⟩)
    have h2 : ∀ y, s y ∈ D.Xo ∧ M.proj (s y) = y → Real.log ((muLine Hd).h (s y)) - Real.log (S.ref.h (s y)) =
        Real.log ((muLine Hd).h (r y)) - Real.log (S.ref.h (r y)) := fun y hy => by
      rw [← hg _ hy.1.1, hy.2]
    rw [h2 x hs.self_of_nhds] at h1
    exact ContinuousAt.continuousWithinAt (h1.congr' (hs.mono fun y hy => h2 y hy))
  · intro x hx
    have := S.ph_eq (r x) ⟨⟨hr x, hx.1⟩, hr x⟩ (by rw [hr']; exact hx.2)
    rw [hr'] at this
    exact this.symm
end LevelTowerAlt.Comparison₂
