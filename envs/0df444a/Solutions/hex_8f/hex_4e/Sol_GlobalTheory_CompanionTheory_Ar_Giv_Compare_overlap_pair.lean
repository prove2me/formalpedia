-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Giv.Compare.overlap_pair
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T08:51:58.011194+00:00
-- url     : https://prove2.me/submissions/22a7691d-4c30-407e-9ccb-77cd20ea48ba

import Mathlib
import Definitions.hex_d6.hex_3c.Def_ReciprocityTheory_AnalyticForms_LeviForms_RegGlue
import Definitions.hex_4a.hex_b9.Def_ReciprocityTheory_AnalyticForms_LeviForms_RegChartC
import Definitions.hex_3c.hex_fa.Def_ReciprocityTheory_AnalyticForms_LeviForms_TailCut
import Definitions.hex_75.hex_85.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_GluedLocalRegularizationsOnAtlas
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CompanionTheory_Ar_Giv_Compare_exists_lip_near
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
open MeasureTheory Metric Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.AnForm.M.FinHolAtlas
open scoped ContDiff
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Giv
open GlobalTheory.CompanionTheory.Ar.Giv.Compare
open ReciprocityTheory.AnForm.P.RegularChartScaling
namespace GlobalTheory.CompanionTheory.Ar.Giv.Compare
theorem _root_.solution {e : ℕ} {X : Type} [TopologicalSpace X] [T2Space X] (B : FinHolAtlas e X)
    (j k : Fin B.n) (h2 : ∀ j, closedBall (0 : Fin e → ℂ) 2 ⊆ (B.chart j).target) (g : X → ℝ)
    (hg : ContDiffOn ℝ 1 (g ∘ (B.chart j).symm)
      ((B.chart j).target ∩ (B.chart j).symm ⁻¹' (B.chart k).source)) :
    ∃ r L : ℝ, 0 < r ∧ 0 ≤ L ∧ ∀ y ∈ chartBall B j (5 / 4) ∩ chartBall B k (5 / 4),
      ∀ w ∈ closedBall (B.chart j y) r, w ∈ (B.chart j).target ∧
        (B.chart j).symm w ∈ (B.chart k).source ∧
        ‖B.chart k ((B.chart j).symm w) - B.chart k y‖ ≤ L * ‖w - B.chart j y‖ ∧
        |g ((B.chart j).symm w) - g y| ≤ L * ‖w - B.chart j y‖ := by
  have hsubB : ∀ i, closedBall (0 : Fin e → ℂ) (5 / 4) ⊆ (B.chart i).target := fun i =>
    (closedBall_subset_closedBall (by norm_num)).trans (h2 i)
  have hKi : ∀ i, IsCompact ((B.chart i).symm '' closedBall (0 : Fin e → ℂ) (5 / 4)) := fun i =>
    (isCompact_closedBall _ _).image_of_continuousOn ((B.chart i).continuousOn_symm.mono (hsubB i))
  set K : Set X := (B.chart j).symm '' closedBall (0 : Fin e → ℂ) (5 / 4) ∩
    (B.chart k).symm '' closedBall (0 : Fin e → ℂ) (5 / 4) with hKdef
  have hKc : IsCompact K := (hKi j).inter (hKi k)
  have hKj : K ⊆ (B.chart j).source := by
    rintro _ ⟨⟨z, hz, rfl⟩, -⟩
    exact (B.chart j).map_target (hsubB j hz)
  have hKk : K ⊆ (B.chart k).source := by
    rintro p ⟨-, ⟨z, hz, rfl⟩⟩
    exact (B.chart k).map_target (hsubB k hz)
  set Ω := (B.chart j).target ∩ (B.chart j).symm ⁻¹' (B.chart k).source with hΩdef
  have hΩ : IsOpen Ω := (B.chart j).isOpen_inter_preimage_symm (B.chart k).open_source
  have hZc : IsCompact (B.chart j '' K) :=
    hKc.image_of_continuousOn ((B.chart j).continuousOn.mono hKj)
  have hZΩ : B.chart j '' K ⊆ Ω := by
    rintro _ ⟨p, hp, rfl⟩
    refine ⟨(B.chart j).map_source (hKj hp), ?_⟩
    rw [Set.mem_preimage, (B.chart j).left_inv (hKj hp)]
    exact hKk hp
  have hT : ContDiffOn ℝ 1 (B.chart k ∘ (B.chart j).symm) Ω := fun z hz =>
    (((B.holo j k z hz).contDiffAt (n := 1)).restrict_scalars ℝ).contDiffWithinAt
  obtain ⟨r, L, hr, hL, h⟩ := exists_lip_near hΩ hZc hZΩ (hT.prodMk hg)
  refine ⟨r, L, hr, hL, fun y hy w hw => ?_⟩
  have hyj : y ∈ (B.chart j).source := hy.1.1
  have hyk : y ∈ (B.chart k).source := hy.2.1
  have hyK : y ∈ K := by
    refine ⟨⟨B.chart j y, ball_subset_closedBall hy.1.2, (B.chart j).left_inv hyj⟩,
      ⟨B.chart k y, ball_subset_closedBall hy.2.2, (B.chart k).left_inv hyk⟩⟩
  obtain ⟨hwΩ, hb⟩ := h (B.chart j y) ⟨y, hyK, rfl⟩ w hw
  simp only [Function.comp, (B.chart j).left_inv hyj] at hb
  refine ⟨hwΩ.1, hwΩ.2, (norm_fst_le _).trans hb, ?_⟩
  have := (norm_snd_le _).trans hb
  simpa [Real.norm_eq_abs] using this
end GlobalTheory.CompanionTheory.Ar.Giv.Compare
