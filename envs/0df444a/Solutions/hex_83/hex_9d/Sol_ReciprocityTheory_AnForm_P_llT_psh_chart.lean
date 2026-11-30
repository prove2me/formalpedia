-- Prove2me | solution 1 for ReciprocityTheory.AnForm.P.llT_psh_chart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T13:47:57.868387+00:00
-- url     : https://prove2.me/submissions/4051875a-4791-49e1-8722-cdae8025708b

import Definitions.hex_fc.hex_39.Def_ReciprocityTheory_AnalyticForms_LeviForms_ProjectiveLineSecondChartSymmOfNe
import Definitions.hex_17.hex_85.Def_ReciprocityTheory_AnalyticForms_LeviForms_ProjLineChartTarget
import Theorems.hex_b8.hex_2a.Thm_ReciprocityTheory_AnForm_P_two_le_inf
import Theorems.hex_73.hex_b1.Thm_P2M_ReciprocityTheory_AnForm_P_fsPot_chart__d3e5fdd5c6a3
import Theorems.hex_2b.hex_67.Thm_ReciprocityTheory_AnForm_P_llT_chart_eq
import Theorems.hex_eb.hex_a8.Thm_ReciprocityTheory_AnForm_P_contDiffOn_llwChart
import Theorems.hex_0e.hex_11.Thm_ReciprocityTheory_AnForm_P_llT_near_pole
import Theorems.hex_55.hex_16.Thm_ReciprocityTheory_AnForm_A_regMaxLevi_thm
import Theorems.hex_90.hex_0b.Thm_ReciprocityTheory_AnForm_A_regMax_add_const
import Theorems.hex_d0.hex_6b.Thm_ReciprocityTheory_AnForm_A_two_le_inf
import Theorems.hex_ce.hex_e2.Thm_ReciprocityTheory_AnForm_M_contDiff_fsQ
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_38.hex_e2.Thm_ReciprocityTheory_AnForm_M_projLineAtlas_chart1
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_c3.hex_d2.Thm_ReciprocityTheory_AnForm_P_contDiffOn_fsGk
import Theorems.hex_c1.hex_e1.Thm_ReciprocityTheory_AnForm_P_epsT_two
import Theorems.hex_c9.hex_f9.Thm_ReciprocityTheory_AnForm_P_eps_pos
import Theorems.hex_22.hex_6a.Thm_ReciprocityTheory_AnForm_P_finset_fin_two_eq_cases
import Theorems.hex_d9.hex_a7.Thm_ReciprocityTheory_AnForm_P_fsGk_one
import Theorems.hex_a0.hex_ea.Thm_ReciprocityTheory_AnForm_P_fsGk_zero
import Theorems.hex_e5.hex_8b.Thm_ReciprocityTheory_AnForm_P_isOpen_goodSet
import Theorems.hex_05.hex_b3.Thm_ReciprocityTheory_AnForm_P_levi_combo_nonneg
import Theorems.hex_4a.hex_07.Thm_ReciprocityTheory_AnForm_P_levi_simple_nonneg
import Theorems.hex_05.hex_8a.Thm_ReciprocityTheory_AnForm_levi_congr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply
attribute [local simp] ReciprocityTheory.AnForm.P.fsGk_one
attribute [local simp] ReciprocityTheory.AnForm.P.fsGk_zero



set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.P
open MeasureTheory ReciprocityTheory.AnForm.M FinHolAtlas Filter Topology
open scoped ContDiff
noncomputable section
namespace ReciprocityTheory.AnForm.P
theorem _root_.solution (t : ℝ) (ht : 0 < t) (ht0 : t ≤ T0) (x : OnePoint ℂ) (j : Fin 2)
    (y : Fin 1 → ℂ) (hy : y ∈ (p1.chart j).target ∩ (p1.chart j).symm ⁻¹' fsPot.U x)
    (v : Fin 1 → ℂ) :
    0 ≤ levi (fun w => fsPot.φ x ((p1.chart j).symm w) + llT t ((p1.chart j).symm w) +
      epsT 2 t * fsPot.φ x ((p1.chart j).symm w)) y v := by
  obtain ⟨k, hφw, hk⟩ := fsPot_chart' x j
  have hDo : IsOpen ((p1.chart j).target ∩ (p1.chart j).symm ⁻¹' fsPot.U x) :=
    (p1.chart j).isOpen_inter_preimage_symm (fsPot.isOpen_U x)
  have hη := eps_pos ht ht0
  have ha : 1 ≤ 1 + epsT 2 t := by rw [epsT_two]; linarith
  have hyk : k = 1 → y 0 ≠ 0 := hk y hy
  by_cases hyj : j = 1 → y 0 ≠ 0
  · have hNo : IsOpen (((p1.chart j).target ∩ (p1.chart j).symm ⁻¹' fsPot.U x) ∩
        {w : Fin 1 → ℂ | j = 1 → w 0 ≠ 0}) := hDo.inter (isOpen_goodSet j)
    have hyN : y ∈ ((p1.chart j).target ∩ (p1.chart j).symm ⁻¹' fsPot.U x) ∩
        {w : Fin 1 → ℂ | j = 1 → w 0 ≠ 0} := ⟨hy, hyj⟩
    have hEq : (fun w => fsPot.φ x ((p1.chart j).symm w) + llT t ((p1.chart j).symm w) +
        epsT 2 t * fsPot.φ x ((p1.chart j).symm w)) =ᶠ[𝓝 y]
        fun w => ReciprocityTheory.AnForm.A.regMax (epsT 1 t) (fun i =>
          ![-Real.log (Real.exp 1 + 2 * fsGk j (fsQ w)), -Real.log (Real.log (1 / t))] i +
            (1 + epsT 2 t) * fsGk k (fsQ w)) := by
      filter_upwards [hNo.mem_nhds hyN] with w hw
      rw [hφw, llT_chart_eq t j w hw.2, ReciprocityTheory.AnForm.A.regMax_add_const]
      ring
    rw [levi_congr hEq]
    refine ReciprocityTheory.AnForm.A.regMaxLevi_thm 1 (Fin 2) (epsT 1 t) _
      (fun i w => ![-Real.log (Real.exp 1 + 2 * fsGk j (fsQ w)), -Real.log (Real.log (1 / t))] i +
        (1 + epsT 2 t) * fsGk k (fsQ w)) hNo hη ?_ y hyN v 0 ?_
    · intro i
      have hG : ContDiffOn ℝ ∞ (fun w => fsGk k (fsQ w))
          (((p1.chart j).target ∩ (p1.chart j).symm ⁻¹' fsPot.U x) ∩
            {w : Fin 1 → ℂ | j = 1 → w 0 ≠ 0}) :=
        (contDiffOn_fsGk k).mono (fun w hw => hk w hw.1)
      rcases finset_fin_two_eq_cases i with rfl | rfl
      · exact ((((contDiffOn_llwChart j).mono (fun w hw => hw.2)).add
          ((contDiffOn_const (c := 1 + epsT 2 t)).mul hG)).of_le two_le_inf).congr (fun w _ => by simp)
      · exact (((contDiffOn_const (c := -Real.log (Real.log (1 / t)))).add
          ((contDiffOn_const (c := 1 + epsT 2 t)).mul hG)).of_le two_le_inf).congr (fun w _ => by simp)
    · intro i
      rcases finset_fin_two_eq_cases i with rfl | rfl
      · exact levi_combo_nonneg (a := 1 + epsT 2 t) (b := 0) ha k j hyk hyj
          (Eventually.of_forall fun w => by
            simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]; ring) v
      · exact levi_simple_nonneg (a := 1 + epsT 2 t) (b := -Real.log (Real.log (1 / t)))
          (by linarith) k hyk (Eventually.of_forall fun w => by
            simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]; ring) v
  · push Not at hyj
    obtain ⟨rfl, hy0⟩ := hyj
    obtain ⟨δ, hδ, hpole⟩ := llT_near_pole t ht ht0
    have hW : {w : Fin 1 → ℂ | fsQ w < δ} ∈ 𝓝 y :=
      (isOpen_lt contDiff_fsQ.continuous continuous_const).mem_nhds (by simp [fsQ, hy0, hδ])
    refine levi_simple_nonneg (a := 1 + epsT 2 t) (b := -Real.log (Real.log (1 / t)))
      (by linarith) k hyk ?_ v
    filter_upwards [hW] with w hw
    rw [hφw, projLineAtlas_chart1, hpole w hw]
    ring
end ReciprocityTheory.AnForm.P
