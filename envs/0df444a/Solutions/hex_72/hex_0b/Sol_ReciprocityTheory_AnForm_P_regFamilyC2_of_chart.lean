-- Prove2me | solution 1 for ReciprocityTheory.AnForm.P.regFamilyC2_of_chart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T02:28:43.323887+00:00
-- url     : https://prove2.me/submissions/1064673c-6082-4ada-80ad-d8920412ed81

import Definitions.hex_bd.hex_4f.Def_ReciprocityTheory_AnalyticForms_LeviForms_IsRegFamilyInhabitStatement
import Definitions.hex_f4.hex_78.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffFubiniStudyRatioCompChart0
import Definitions.hex_17.hex_85.Def_ReciprocityTheory_AnalyticForms_LeviForms_ProjLineChartTarget
import Definitions.hex_38.hex_06.Def_ReciprocityTheory_AnalyticForms_LeviForms_ProjectiveLineLogLogRegularized
import Theorems.hex_1d.hex_60.Thm_ReciprocityTheory_AnForm_P_tuo_of_eventually
import Theorems.hex_43.hex_3d.Thm_ReciprocityTheory_AnForm_P_chartV_iff
import Theorems.hex_eb.hex_a8.Thm_ReciprocityTheory_AnForm_P_contDiffOn_llwChart
import Theorems.hex_e4.hex_13.Thm_ReciprocityTheory_AnForm_P_ell_ge
import Theorems.hex_f3.hex_d0.Thm_ReciprocityTheory_AnForm_P_eps_le_one
import Theorems.hex_c9.hex_f9.Thm_ReciprocityTheory_AnForm_P_eps_pos
import Theorems.hex_e5.hex_8b.Thm_ReciprocityTheory_AnForm_P_isOpen_goodSet
import Theorems.hex_2b.hex_67.Thm_ReciprocityTheory_AnForm_P_llT_chart_eq
import Theorems.hex_85.hex_69.Thm_ReciprocityTheory_AnForm_P_projectiveLineLogLog_chart
import Theorems.hex_f6.hex_23.Thm_ReciprocityTheory_AnForm_P_rm_eq_left


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.P
open MeasureTheory ReciprocityTheory.AnForm.M FinHolAtlas Filter Topology
open scoped ContDiff
noncomputable section
namespace ReciprocityTheory.AnForm.P
theorem _root_.solution (j : Fin 2) (K : Set (Fin 1 → ℂ))
    (hK : K ⊆ (p1.chart j).target ∩ (p1.chart j).symm ⁻¹' (bdry projectiveLinePairSection)ᶜ) (hKc : IsCompact K) :
    TendstoUniformlyOn (fun t => llT t ∘ (p1.chart j).symm) (llw ∘ (p1.chart j).symm)
        (nhdsWithin 0 (Set.Ioi 0)) K ∧
      TendstoUniformlyOn (fun t => fderiv ℝ (llT t ∘ (p1.chart j).symm))
        (fderiv ℝ (llw ∘ (p1.chart j).symm)) (nhdsWithin 0 (Set.Ioi 0)) K ∧
      TendstoUniformlyOn (fun t => fderiv ℝ (fderiv ℝ (llT t ∘ (p1.chart j).symm)))
        (fderiv ℝ (fderiv ℝ (llw ∘ (p1.chart j).symm))) (nhdsWithin 0 (Set.Ioi 0)) K := by
  have hVeq : (p1.chart j).target ∩ (p1.chart j).symm ⁻¹' (bdry projectiveLinePairSection)ᶜ =
      {w | j = 1 → w 0 ≠ 0} := Set.ext fun w => chartV_iff j w
  have hVo : IsOpen ((p1.chart j).target ∩ (p1.chart j).symm ⁻¹' (bdry projectiveLinePairSection)ᶜ) := by
    rw [hVeq]; exact isOpen_goodSet j
  obtain ⟨δ, hδ, hδV⟩ := hKc.exists_cthickening_subset_open hVo hK
  have hC : IsCompact (Metric.cthickening δ K) := hKc.cthickening
  have hgc : ContinuousOn (fun w => -Real.log (Real.exp 1 + 2 * fsGk j (fsQ w)))
      (Metric.cthickening δ K) :=
    (contDiffOn_llwChart j).continuousOn.mono (fun w hw => (chartV_iff j w).1 (hδV hw))
  obtain ⟨m, hm⟩ := hC.bddBelow_image hgc
  have hT : 0 < min T0 (Real.exp (-Real.exp (1 - m))) := lt_min (Real.exp_pos _) (Real.exp_pos _)
  have hev : ∀ᶠ t in nhdsWithin 0 (Set.Ioi 0), ∀ w ∈ Metric.cthickening δ K,
      llT t ((p1.chart j).symm w) = llw ((p1.chart j).symm w) := by
    filter_upwards [Ioo_mem_nhdsGT hT] with t ht
    intro w hw
    have ht0 : t ≤ T0 := le_trans ht.2.le (min_le_left _ _)
    have ht1 : t ≤ Real.exp (-Real.exp (1 - m)) := le_trans ht.2.le (min_le_right _ _)
    have hwj : j = 1 → w 0 ≠ 0 := (chartV_iff j w).1 (hδV hw)
    rw [llT_chart_eq t j w hwj, projectiveLineLogLog_chart j w hwj]
    apply rm_eq_left (eps_pos ht.1 ht0).le
    have h1 : Real.exp (1 - m) ≤ Real.log (1 / t) := ell_ge ht.1 ht1
    have h2 : 1 - m ≤ Real.log (Real.log (1 / t)) := by
      have := Real.log_le_log (Real.exp_pos _) h1
      rwa [Real.log_exp] at this
    have h3 := eps_le_one ht.1 ht0
    have h4 : m ≤ -Real.log (Real.exp 1 + 2 * fsGk j (fsQ w)) := hm ⟨w, hw, rfl⟩
    linarith
  have hloc : ∀ᶠ t in nhdsWithin 0 (Set.Ioi 0), ∀ y ∈ K,
      (llT t ∘ (p1.chart j).symm) =ᶠ[𝓝 y] (llw ∘ (p1.chart j).symm) := by
    filter_upwards [hev] with t ht y hy
    have hmem : Metric.thickening δ K ∈ 𝓝 y :=
      Metric.isOpen_thickening.mem_nhds (Metric.self_subset_thickening hδ K hy)
    filter_upwards [hmem] with w hw
    exact ht w (Metric.thickening_subset_cthickening δ K hw)
  refine ⟨tuo_of_eventually ?_, tuo_of_eventually ?_, tuo_of_eventually ?_⟩
  · filter_upwards [hloc] with t ht y hy
    exact (ht y hy).eq_of_nhds
  · filter_upwards [hloc] with t ht y hy
    exact (ht y hy).fderiv_eq (𝕜 := ℝ)
  · filter_upwards [hloc] with t ht y hy
    exact ((ht y hy).fderiv (𝕜 := ℝ)).fderiv_eq (𝕜 := ℝ)
end ReciprocityTheory.AnForm.P
