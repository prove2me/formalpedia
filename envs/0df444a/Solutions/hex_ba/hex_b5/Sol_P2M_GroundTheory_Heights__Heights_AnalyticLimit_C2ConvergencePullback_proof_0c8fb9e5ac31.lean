-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_AnalyticLimit_C2ConvergencePullback_proof_0c8fb9e5ac31
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T11:30:49.54315+00:00
-- url     : https://prove2.me/submissions/32ffd616-4eef-4eea-ad5b-05322e655f92

import Mathlib
import Definitions.hex_1f.hex_21.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_StatementsPullback
import Definitions.hex_d5.hex_0a.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_TendstoLocallyUniformlyOnOfNhds
import Theorems.hex_05.hex_7d.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_C2ConvergencePullback_tendstoLocallyUniformlyOn_of_nhds_ec2b01193383
import Theorems.hex_aa.hex_3c.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_C2ConvergencePullback_local_c2_convergence_pullback_11f147294fe5
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.AnalyticLimit
open Filter Topology Set ContinuousLinearMap
open scoped ContDiff
open ReciprocityTheory.AnForm.M (FinHolAtlas HoloMap)
noncomputable section
namespace GroundTheory.Heights₂.Heights.AnalyticLimit
namespace C2ConvergencePullback
theorem _root_.solution : C2ConvergencePullback.Statement := by
  intro D E Y Z _ _ B A f hf V hV g φ φ' hφ hφ' hg hconv j K hK hKs
  have hOo : IsOpen ((B.chart j).target ∩ (B.chart j).symm ⁻¹' (f ⁻¹' V)) :=
    (B.chart j).isOpen_inter_preimage_symm (hV.preimage hf.1)
  have h2 : (2 : WithTop ℕ∞) ≤ ∞ := by
    first | exact_mod_cast (le_top : (2 : ℕ∞) ≤ ⊤) | simp | exact WithTop.coe_le_coe.2 le_top
  have hloc : ∀ y0 ∈ (B.chart j).target ∩ (B.chart j).symm ⁻¹' (f ⁻¹' V), ∃ N ∈ 𝓝 y0,
      TendstoUniformlyOn (fun t y => (g t ∘ f) ((B.chart j).symm y))
        (fun y => φ' ((B.chart j).symm y)) (𝓝[>] 0) N ∧
      TendstoUniformlyOn (fun t y => fderiv ℝ (fun y' => (g t ∘ f) ((B.chart j).symm y')) y)
        (fun y => fderiv ℝ (fun y' => φ' ((B.chart j).symm y')) y) (𝓝[>] 0) N ∧
      TendstoUniformlyOn
        (fun t y => fderiv ℝ (fderiv ℝ fun y' => (g t ∘ f) ((B.chart j).symm y')) y)
        (fun y => fderiv ℝ (fderiv ℝ fun y' => φ' ((B.chart j).symm y')) y) (𝓝[>] 0) N := by
    intro y0 hy0
    obtain ⟨k, hk⟩ := A.cover (f ((B.chart j).symm y0))
    set W := (B.chart j).target ∩ (B.chart j).symm ⁻¹' (f ⁻¹' ((A.chart k).source ∩ V)) with hWdef
    have hWo : IsOpen W :=
      (B.chart j).isOpen_inter_preimage_symm (((A.chart k).open_source.inter hV).preimage hf.1)
    have hy0W : y0 ∈ W := ⟨hy0.1, hk, hy0.2⟩
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (hWo.mem_nhds hy0W)
    have hNW : Metric.closedBall y0 (ε / 2) ⊆ W :=
      (Metric.closedBall_subset_ball (half_lt_self hε)).trans hball
    set U := (A.chart k).target ∩ (A.chart k).symm ⁻¹' V with hUdef
    have hUo : IsOpen U := (A.chart k).isOpen_inter_preimage_symm hV
    set τ := A.chart k ∘ f ∘ (B.chart j).symm with hτdef
    have hτ : ∀ y ∈ W, ContDiffAt ℝ 2 τ y := by
      intro y hy
      have ha : AnalyticAt ℂ τ y := hf.2 j k y ⟨hy.1, hy.2.1⟩
      have hR : AnalyticAt ℝ τ y := ha.restrictScalars
      exact hR.contDiffAt
    have hWU : MapsTo τ W U := by
      intro y hy
      refine ⟨(A.chart k).map_source hy.2.1, ?_⟩
      show (A.chart k).symm ((A.chart k) (f ((B.chart j).symm y))) ∈ V
      rw [(A.chart k).left_inv hy.2.1]
      exact hy.2.2
    have hN : IsCompact (Metric.closedBall y0 (ε / 2)) := isCompact_closedBall _ _
    have hτN : IsCompact (τ '' Metric.closedBall y0 (ε / 2)) :=
      hN.image_of_continuousOn fun y hy => (hτ y (hNW hy)).continuousAt.continuousWithinAt
    obtain ⟨c0, c1, c2⟩ := hconv k _ hτN ((hWU.mono_left hNW).image_subset)
    refine ⟨Metric.closedBall y0 (ε / 2), Metric.closedBall_mem_nhds y0 (half_pos hε), ?_⟩
    refine C2ConvergencePullback.local_c2_convergence_pullback (G := fun t z => g t ((A.chart k).symm z))
      (Φ := fun z => φ ((A.chart k).symm z)) hWo hτ hWU ?_ ?_ ?_ ?_ hN hNW c0 c1 c2
    · filter_upwards [hg] with t ht z hz
      have hs := (show A.SmoothOn Set.univ (g t) from ht) k
      exact (hs.contDiffAt (((A.chart k).isOpen_inter_preimage_symm isOpen_univ).mem_nhds
        ⟨hz.1, trivial⟩)).of_le h2
    · intro z hz
      exact ((hφ k).contDiffAt (hUo.mem_nhds hz)).of_le h2
    · intro t y hy
      show g t (f ((B.chart j).symm y)) =
        g t ((A.chart k).symm ((A.chart k) (f ((B.chart j).symm y))))
      rw [(A.chart k).left_inv hy.2.1]
    · intro y hy
      show φ' ((B.chart j).symm y) = φ ((A.chart k).symm ((A.chart k) (f ((B.chart j).symm y))))
      rw [(A.chart k).left_inv hy.2.1]
      exact hφ' _ hy.2.2
  refine ⟨?_, ?_, ?_⟩
  · refine (tendstoLocallyUniformlyOn_iff_forall_isCompact hOo).1
      (C2ConvergencePullback.tendstoLocallyUniformlyOn_of_nhds fun y hy => ?_) K hKs hK
    obtain ⟨N, hN, h, -, -⟩ := hloc y hy
    exact ⟨N, hN, h⟩
  · refine (tendstoLocallyUniformlyOn_iff_forall_isCompact hOo).1
      (C2ConvergencePullback.tendstoLocallyUniformlyOn_of_nhds fun y hy => ?_) K hKs hK
    obtain ⟨N, hN, -, h, -⟩ := hloc y hy
    exact ⟨N, hN, h⟩
  · refine (tendstoLocallyUniformlyOn_iff_forall_isCompact hOo).1
      (C2ConvergencePullback.tendstoLocallyUniformlyOn_of_nhds fun y hy => ?_) K hKs hK
    obtain ⟨N, hN, -, -, h⟩ := hloc y hy
    exact ⟨N, hN, h⟩
end C2ConvergencePullback
end GroundTheory.Heights₂.Heights.AnalyticLimit
