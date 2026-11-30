-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Regular_BoundedGlue_proof_d6b5ddec5d81
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T11:55:37.213137+00:00
-- url     : https://prove2.me/submissions/c623e809-a5c7-4cc5-b774-c1c2a1f2e2d2

import Mathlib
import Definitions.hex_97.hex_04.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshRegMax
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_a0.hex_97.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_RegMaxReindex
import Definitions.hex_77.hex_2e.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_GlueCharts
import Definitions.hex_cf.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_BoundedStatements
import Definitions.hex_14.hex_05.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_PBoundedGlue
import Theorems.hex_2c.hex_b1.Thm_P2M_GroundTheory_Heights__Heights_Regular_PotentialCharts_glue_eventually_of_close_bb9fb9720f63
import Theorems.hex_e1.hex_8d.Thm_P2M_GroundTheory_Heights__Heights_Regular_BoundedPshData_smoothed_local_1729999991af
import Theorems.hex_83.hex_8b.Thm_P2M_GroundTheory_Heights__Heights_Regular_BoundedPshData_arg_contDiffAt_770a347dfdf8
import Theorems.hex_81.hex_54.Thm_P2M_GroundTheory_Heights__Heights_Regular_PotentialCharts_mid_subset_source_96b409876f03
import Theorems.hex_4b.hex_16.Thm_P2M_GroundTheory_Heights__Heights_Regular_RegChartData_smoothed_local_a8630248a862
import Theorems.hex_2f.hex_81.Thm_P2M_GroundTheory_Heights__Heights_Regular_analyticAt_comp_symm_of_holoOn_7994d19dece0
import Theorems.hex_58.hex_f9.Thm_P2M_GroundTheory_Heights__Heights_Regular_analyticAt_transition_63e9fc06e079
import Theorems.hex_f4.hex_5c.Thm_P2M_GroundTheory_Heights__Heights_Regular_contDiffAt_comp_symm_of_smoothOn_ea30a6a65011
import Theorems.hex_55.hex_16.Thm_ReciprocityTheory_AnForm_A_regMaxLevi_thm
import Theorems.hex_a4.hex_02.Thm_ReciprocityTheory_AnForm_A_regMax_thm
import Theorems.hex_04.hex_77.Thm_ReciprocityTheory_AnForm_levi_add_smul
import Theorems.hex_7e.hex_cd.Thm_ReciprocityTheory_AnForm_levi_comp
import Theorems.hex_05.hex_8a.Thm_ReciprocityTheory_AnForm_levi_congr
import Theorems.hex_d7.hex_53.Thm_ReciprocityTheory_AnForm_levi_re_analytic


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Regular
open Metric Filter Topology Set
open scoped ContDiff
open ReciprocityTheory.AnForm.A (IsPsh Mollifier molli regMax shrink)
open ReciprocityTheory.AnForm.M (FinHolAtlas IsCompatChart)
open ReciprocityTheory.AnForm (levi levi_congr levi_comp levi_add_smul levi_re_analytic)
noncomputable section
open Classical
namespace GroundTheory.Heights₂.Heights.Regular
namespace BoundedGlue
theorem _root_.solution : BoundedGlue.Statement := by
  intro X _ _ _ D A B ρ η Cη t ε hcut ht hε hball hcmp
  have hloc := B.glue_eventually_of_close (fun j x => B.phReg ρ t j x) η hcut hε.le hcmp
  refine ⟨fun i y hy => ?_, fun k x hx w => ?_⟩
  ·
    have hyt : y ∈ (A.chart i).target := hy.1
    have hx₀ : (A.chart i).symm y ∈ (A.chart i).source := (A.chart i).map_target hyt
    have hψ : IsCompatChart A (A.chart i) := fun l => ⟨A.holo l i, A.holo i l⟩
    have hyx : A.chart i ((A.chart i).symm y) = y := (A.chart i).right_inv hyt
    have hG : ContDiffAt ℝ ∞ (fun y' => regMax ε (fun j : {j // (A.chart i).symm y ∈ B.mid j} =>
        B.phReg ρ t j ((A.chart i).symm y') + 4 * ε * η j ((A.chart i).symm y')) + ε / 2) y := by
      have hr := ((ReciprocityTheory.AnForm.A.regMax_thm {j // (A.chart i).symm y ∈ B.mid j}).1 ε hε).1
      refine (hr.contDiffAt.comp y (contDiffAt_pi.2 fun j => ?_)).add contDiffAt_const
      have := B.arg_contDiffAt ρ η (ε := ε) hcut ht hball hψ hx₀ j.2
      rwa [hyx] at this
    refine (hG.congr_of_eventuallyEq ?_).contDiffWithinAt
    exact (((A.chart i).continuousAt_symm hyt).tendsto.eventually (hloc ((A.chart i).symm y))).mono
      fun y' hy' => hy'.2
  ·
    have hψ := B.compat k
    have hxk : x ∈ (B.chart k).source := B.mid_subset_source k hx
    have hzt : B.chart k x ∈ (B.chart k).target := (B.chart k).map_source hxk
    have hqk : ContDiffAt ℝ ∞ (B.q k) (B.chart k x) :=
      (B.q_smooth k).contDiffAt ((B.chart k).open_target.mem_nhds hzt)
    set b : {j // x ∈ B.mid j} → (Fin D → ℂ) → ℝ := fun j y =>
      B.phReg ρ t j ((B.chart k).symm y) + 4 * ε * η j ((B.chart k).symm y) + B.q k y with hb_def
    have hb : ∀ j, ContDiffAt ℝ ∞ (b j) (B.chart k x) := fun j =>
      (B.arg_contDiffAt ρ η (ε := ε) hcut ht hball hψ hxk j.2).add hqk
    have hadd := ((ReciprocityTheory.AnForm.A.regMax_thm {j // x ∈ B.mid j}).1 ε hε).2.2.2.2.2.2.1
    have hgerm : B.chartFun (B.regularised ρ t ε η) k =ᶠ[𝓝 (B.chart k x)]
        fun y => regMax ε (fun j => b j y) + ε / 2 := by
      have ht' : Tendsto (B.chart k).symm (𝓝 (B.chart k x)) (𝓝 x) := by
        have := ((B.chart k).continuousAt_symm hzt).tendsto
        rwa [(B.chart k).left_inv hxk] at this
      filter_upwards [ht'.eventually (hloc x)] with y hy
      simp only [PotentialCharts.chartFun, BoundedPshData.regularised]
      rw [hy.2, hb_def, hadd]
      ring
    have hconst : levi (fun y => regMax ε (fun j => b j y) + ε / 2) (B.chart k x) w =
        levi (fun y => regMax ε (fun j => b j y)) (B.chart k x) w := by
      unfold levi
      have : fderiv ℝ (fun y => regMax ε (fun j => b j y) + ε / 2) =
          fderiv ℝ (fun y => regMax ε (fun j => b j y)) := funext fun _ => fderiv_add_const _
      rw [this]
    rw [levi_congr hgerm w, hconst]
    have hzV : B.chart k x ∈ interior {y | ∀ j, ContDiffAt ℝ 2 (b j) y} :=
      mem_interior_iff_mem_nhds.2 (Filter.eventually_all.2 fun j =>
        ((hb j).of_le (WithTop.coe_le_coe.mpr le_top)).eventually (by simp))
    refine ReciprocityTheory.AnForm.A.regMaxLevi_thm D {j // x ∈ B.mid j} ε _ b isOpen_interior hε
      (fun j y hy => (interior_subset hy j).contDiffWithinAt) _ hzV w _ fun ⟨j, hj⟩ => ?_
    have hxj : x ∈ (B.chart j).source := B.mid_subset_source j hj
    set T := B.chart j ∘ (B.chart k).symm with hT
    have hTa : AnalyticAt ℂ T (B.chart k x) := analyticAt_transition hψ (B.compat j) hxk hxj
    have hTR : ContDiffAt ℝ ∞ T (B.chart k x) := (hTa.restrictScalars (𝕜 := ℝ)).contDiffAt
    have hTz : T (B.chart k x) = B.chart j x := by simp [hT, (B.chart k).left_inv hxk]
    obtain ⟨hS, hSl⟩ := B.smoothed_local ρ ht j (hball j x (subset_closure hj))
    have hq : ContDiffAt ℝ ∞ (B.q j) (B.chart j x) :=
      (B.q_smooth j).contDiffAt ((B.chart j).open_target.mem_nhds ((B.chart j).map_source hxj))
    rw [← hTz] at hS hSl hq
    have h2 : (2 : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
    have hS2 : ContDiffAt ℝ 2 (B.smoothed ρ t j ∘ T) (B.chart k x) := (hS.comp _ hTR).of_le h2
    have hQ2 : ContDiffAt ℝ 2 (fun y => B.q k y - B.q j (T y)) (B.chart k x) :=
      (hqk.sub (hq.comp _ hTR)).of_le h2
    have hE2 : ContDiffAt ℝ 2 (η j ∘ (B.chart k).symm) (B.chart k x) :=
      (contDiffAt_comp_symm_of_smoothOn hψ (B.isOpen_mid j) (hcut.smooth j) hj hxk).of_le h2
    have hF2 : ContDiffAt ℝ 2 (fun y => (B.smoothed ρ t j ∘ T) y + 1 * (B.q k y - B.q j (T y)))
        (B.chart k x) := hS2.add (contDiffAt_const.mul hQ2)
    have hbe : b ⟨j, hj⟩ = fun y => ((B.smoothed ρ t j ∘ T) y + 1 * (B.q k y - B.q j (T y))) +
        4 * ε * (η j ∘ (B.chart k).symm) y := by
      funext y
      simp only [hb_def, BoundedPshData.phReg, hT, Function.comp_apply]
      ring
    have e1 := levi_add_smul (4 * ε) hF2 hE2 w
    have e2 := levi_add_smul 1 hS2 hQ2 w
    have e3 := levi_comp (φ := B.smoothed ρ t j) w hTa (hS.of_le h2)

    have e4 : levi (fun y => B.q k y - B.q j (T y)) (B.chart k x) w = 0 := by
      obtain ⟨W, hWo, hxW, G, hG, hGeq⟩ := B.q_th k x x ⟨B.th.mem_U x, hxk⟩
      obtain ⟨W', hWo', hxW', G', hG', hGeq'⟩ := B.q_th j x x ⟨B.th.mem_U x, hxj⟩
      have hO : IsOpen (W ∩ W' ∩ B.th.U x ∩ (B.chart k).source ∩ (B.chart j).source) :=
        (((hWo.inter hWo').inter (B.th.isOpen_U x)).inter (B.chart k).open_source).inter
          (B.chart j).open_source
      have hxO : x ∈ W ∩ W' ∩ B.th.U x ∩ (B.chart k).source ∩ (B.chart j).source :=
        ⟨⟨⟨⟨hxW, hxW'⟩, B.th.mem_U x⟩, hxk⟩, hxj⟩
      have hev1 : ∀ᶠ y in 𝓝 (B.chart k x),
          (B.chart k).symm y ∈ W ∩ W' ∩ B.th.U x ∩ (B.chart k).source ∩ (B.chart j).source :=
        ((B.chart k).continuousAt_symm hzt).preimage_mem_nhds
          (by rw [(B.chart k).left_inv hxk]; exact hO.mem_nhds hxO)
      have hev := hev1.and ((B.chart k).open_target.mem_nhds hzt)
      have hGa := analyticAt_comp_symm_of_holoOn hψ hG hxW hxk
      have hGa' := analyticAt_comp_symm_of_holoOn hψ hG' hxW' hxk
      have hgerm : (fun y => B.q k y - B.q j (T y)) =ᶠ[𝓝 (B.chart k x)]
          fun y => (((G ∘ (B.chart k).symm) - (G' ∘ (B.chart k).symm)) y).re := by
        filter_upwards [hev] with y hy
        obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, hyt⟩ := hy
        have ek := hGeq _ ⟨⟨h1, h3⟩, h4⟩
        have ej := hGeq' _ ⟨⟨h2, h3⟩, h5⟩
        rw [(B.chart k).right_inv hyt] at ek
        simp only [hT, Function.comp_apply, Pi.sub_apply, Complex.sub_re]
        linarith
      rw [levi_congr hgerm w]
      exact levi_re_analytic (hGa.sub hGa') w
    have hl := hcut.levi_ge j k x ⟨hj, hx⟩ w
    have h4 := mul_le_mul_of_nonneg_left hl (by linarith : (0 : ℝ) ≤ 4 * ε)
    have h0 := hSl (fderiv ℂ T (B.chart k x) w)
    rw [hbe, e1, e2, e3, e4]
    nlinarith
end BoundedGlue
end GroundTheory.Heights₂.Heights.Regular
