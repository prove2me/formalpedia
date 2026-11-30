-- Prove2me | solution 1 for RootFieldNumerics.Desc.ext_manifold
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T15:39:23.512494+00:00
-- url     : https://prove2.me/submissions/dc3f6bcb-3c00-42da-91ca-315034802f3c

import Definitions.hex_f9.hex_6d.Def_Development_WeilBound_CoreStatements_FlagImmersions_Transport
import Definitions.hex_42.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RiemannExtensionOfLogGrowth
import Definitions.hex_74.hex_66.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_DegreeSheets
import Definitions.hex_86.hex_5c.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_AnalyticSubsetChartLocal
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_df.hex_19.Def_Development_WeilBound_CoreStatements_FlagImmersions_ContAtOfHoloOn
import Theorems.hex_2d.hex_2c.Thm_RootFieldNumerics_Desc_local_ext
import Theorems.hex_70.hex_57.Thm_GlobalTheory_CompanionTheory_Ar_CptOrigin_IsFibreWeight_congr
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open RootFieldNumerics
open Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
open RootFieldNumerics.Desc
variable {e : ℕ} {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
namespace RootFieldNumerics.Desc
theorem _root_.solution {A : FinHolAtlas e X} {S U : Set X} {u : X → ℂ} (hS : A.IsAnalyticSubset S) (hi : interior S = ∅)
    (hU : IsOpen U)
    (ha : ∀ k, ∀ q ∈ (A.chart k).target, (A.chart k).symm q ∈ U → (A.chart k).symm q ∉ S →
      AnalyticAt ℂ (fun t => u ((A.chart k).symm t)) q)
    (hb : ∀ x ∈ U, ∃ C : ℝ, ∀ᶠ x' in 𝓝 x, x' ∉ S → ‖u x'‖ ≤ C) :
    ∃ F : X → ℂ, A.HoloOn U F ∧ ∀ x ∈ U, x ∉ S → F x = u x := by
  have hden : Dense Sᶜ := interior_eq_empty_iff_dense_compl.1 hi
  let F : X → ℂ := fun x => limUnder (𝓝[Sᶜ] x) u
  have key : ∀ k, ∀ q ∈ (A.chart k).target, (A.chart k).symm q ∈ U → ∃ w : (Fin e → ℂ) → ℂ, AnalyticAt ℂ w q ∧
      (∀ᶠ t in 𝓝 q, (A.chart k).symm t ∉ S → w t = u ((A.chart k).symm t)) ∧
      ∀ᶠ t in 𝓝 q, w t = F ((A.chart k).symm t) := fun k q hq hqU => by
    obtain ⟨w, hw, he⟩ := local_ext hS hi hU k (ha k) hb hq hqU
    refine ⟨w, hw, he, ?_⟩
    filter_upwards [he.eventually_nhds, hw.eventually_analyticAt, (A.chart k).open_target.mem_nhds hq] with t h1 h2 h3
    have hs := (A.chart k).map_target h3
    have hr := (A.chart k).right_inv h3
    have : (𝓝[Sᶜ] ((A.chart k).symm t)).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (hden _)
    have hc : Tendsto (A.chart k) (𝓝 ((A.chart k).symm t)) (𝓝 t) := by
      have := ((A.chart k).continuousAt hs).tendsto
      rwa [hr] at this
    refine (Tendsto.limUnder_eq ?_).symm
    refine ((h2.continuousAt.tendsto.comp hc).mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [nhdsWithin_le_nhds (hc.eventually h1), nhdsWithin_le_nhds ((A.chart k).open_source.mem_nhds hs),
      self_mem_nhdsWithin] with x h4 h5 h6
    have h7 : (A.chart k).symm (A.chart k x) ∉ S → w (A.chart k x) = u ((A.chart k).symm (A.chart k x)) := h4
    rw [(A.chart k).left_inv h5] at h7
    exact h7 h6
  refine ⟨F, fun k q hq => ?_, fun x hx hxS => ?_⟩
  · obtain ⟨w, hw, -, he⟩ := key k q hq.1 hq.2
    exact hw.congr he
  · obtain ⟨k, hk⟩ := A.cover x
    have hl := (A.chart k).left_inv hk
    obtain ⟨w, -, h1, h2⟩ := key k _ ((A.chart k).map_source hk) (by rwa [hl])
    have h3 := h1.self_of_nhds
    have h4 := h2.self_of_nhds
    rw [hl] at h3 h4
    rw [← h4, h3 hxS]
end RootFieldNumerics.Desc
