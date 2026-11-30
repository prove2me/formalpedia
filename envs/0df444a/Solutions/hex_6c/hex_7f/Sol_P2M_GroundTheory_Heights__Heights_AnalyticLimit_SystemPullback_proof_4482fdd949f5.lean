-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_AnalyticLimit_SystemPullback_proof_4482fdd949f5
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T11:34:57.962749+00:00
-- url     : https://prove2.me/submissions/d033edec-f42e-4786-a3e0-43399b7df2af

import Mathlib
import Definitions.hex_fe.hex_4b.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_DegreeInt
import Definitions.hex_41.hex_1b.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_Pullback
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_1f.hex_21.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_StatementsPullback
import Definitions.hex_e6.hex_5f.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_Pullback
import Theorems.hex_39.hex_2f.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_smooth_comp_3b339a83f4fb
import Theorems.hex_1d.hex_d5.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_thGe_pullback_8f8f663f6bbe
import Theorems.hex_cf.hex_cc.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Regular_ChartLeviThGe_compat_chart_63c19b4cc322
import Theorems.hex_6e.hex_88.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Regular_ChartLeviThGe_contDiffAt_comp_symm_0d25af8a761a
import Theorems.hex_04.hex_77.Thm_ReciprocityTheory_AnForm_levi_add_smul
import Theorems.hex_7e.hex_cd.Thm_ReciprocityTheory_AnForm_levi_comp
import Theorems.hex_05.hex_8a.Thm_ReciprocityTheory_AnForm_levi_congr
import Theorems.hex_a3.hex_3c.Thm_ReciprocityTheory_AnForm_levi_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.AnalyticLimit
open MeasureTheory Filter Topology
open scoped ContDiff
open ReciprocityTheory.AnForm (levi levi_congr levi_comp levi_zero levi_add_smul)
open ReciprocityTheory.AnForm.M (FinHolAtlas LocPot IsPotential HoloMap IsDegreeOff mInt MIntegrable)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Regular (RegChartData ThGe ell errE)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Regular.ChartLeviThGe (compat_chart contDiffAt_comp_symm)
noncomputable section
namespace GroundTheory.Heights₂.Heights.AnalyticLimit
namespace SystemPullback
theorem _root_.solution (hc2 : C2ConvergencePullback.Statement) : SystemPullback.Statement := by
  intro D E Y Z _ _ B A R' R f hP S
  obtain ⟨K, hK⟩ := hP.om_le
  have hYo : ∀ y ∈ R'.Yo, f y ∈ R.Yo := fun y hy => by rw [hP.Yo_eq] at hy; exact hy
  obtain ⟨C', hC'⟩ : ∃ C' : ℝ, C' = (|K| + 1) * |S.C| := ⟨_, rfl⟩
  have hCC' : |S.C| ≤ C' := by
    rw [hC']; exact le_mul_of_one_le_left (abs_nonneg _) (by linarith [abs_nonneg K])
  have herr : ∀ c t, errE c t = c * (Real.log (ell t) / ell t) := fun c t => by
    unfold errE; ring
  have ha : ∀ t, 1 ≤ ell t → 0 ≤ Real.log (ell t) / ell t := fun t h =>
    div_nonneg (Real.log_nonneg h) (by linarith)
  have hle : ∀ t, 1 ≤ ell t → errE S.C t ≤ errE C' t := fun t h => by
    rw [herr, herr]; exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans hCC') (ha t h)
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), A.Smooth (S.ph t) := by
    filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT (Real.exp_pos (-S.ell₀))] with t ht ht'
    refine S.smooth t ht ?_
    have h1 : Real.log t < -S.ell₀ := by
      have := Real.log_lt_log ht ht'.2
      rwa [Real.log_exp] at this
    show S.ell₀ ≤ Real.log t⁻¹
    rw [Real.log_inv]; linarith
  have hc := hc2 B A f hP.holo R.Yo R.isOpen_Yo S.ph R.φ R'.φ R.φ_smooth
    (fun y hy => hP.φ_eq y (by rw [hP.Yo_eq]; exact hy)) hev S.c2
  refine ⟨{ ph := fun t y => S.ph t (f y)
            C := C'
            ell₀ := max S.ell₀ 1
            smooth := ?_
            le_ph := ?_
            ph_le := ?_
            le_log := ?_
            thGe := ?_
            near := ?_
            far := ?_
            mono := ?_
            c2 := ?_ }, fun _ _ => rfl⟩
  · intro t ht hℓ
    exact smooth_comp hP.holo (S.smooth t ht (le_of_max_le_left hℓ))
  · intro t ht hℓ y hy
    rw [hP.φ_eq y hy]
    exact S.le_ph t ht (le_of_max_le_left hℓ) (f y) (hYo y hy)
  · intro t ht hℓ y
    exact (S.ph_le t ht (le_of_max_le_left hℓ) (f y)).trans ((le_abs_self _).trans hCC')
  · intro t ht hℓ y
    have hl : 0 ≤ Real.log (ell t) := Real.log_nonneg (le_of_max_le_right hℓ)
    have h1 := S.le_log t ht (le_of_max_le_left hℓ) (f y)
    have h2 := mul_le_mul_of_nonneg_right ((le_abs_self S.C).trans hCC') hl
    linarith
  · intro t ht hℓ
    refine thGe_pullback hP hK (S.smooth t ht (le_of_max_le_left hℓ))
      (S.thGe t ht (le_of_max_le_left hℓ)) ?_
    have h0 := ha t (le_of_max_le_right hℓ)
    rw [herr, herr, abs_mul, abs_of_nonneg h0, hC']
    nlinarith [mul_nonneg (abs_nonneg S.C) h0, abs_nonneg K]
  · intro t ht hℓ y hy hr
    rw [hP.r_eq y hy] at hr
    rw [hP.φ_eq y hy]
    have h1 := S.near t ht (le_of_max_le_left hℓ) (f y) (hYo y hy) hr
    have h2 := hle t (le_of_max_le_right hℓ)
    linarith
  · intro t ht hℓ y hy
    rw [hP.φ_eq y hy, hP.r_eq y hy]
    have h1 := S.far t ht (le_of_max_le_left hℓ) (f y) (hYo y hy)
    have hr : 0 ≤ R.r (f y) := by linarith [R.one_le_r (f y) (hYo y hy)]
    have h2 := mul_le_mul_of_nonneg_right (hle t (le_of_max_le_right hℓ)) hr
    linarith
  · intro t t₀ ht htt hℓ y
    have h1 : 1 ≤ ell t₀ := le_of_max_le_right hℓ
    have h0 := ha t₀ h1
    have hm := S.mono t t₀ ht htt (le_of_max_le_left hℓ) (f y)
    have hsq : S.C * S.C ≤ C' * C' := by
      have := mul_self_le_mul_self (abs_nonneg S.C) hCC'
      rwa [abs_mul_abs_self] at this
    have h2 := mul_le_mul_of_nonneg_right hsq h0
    rw [herr] at hm
    rw [herr]
    nlinarith
  · intro k K' hK' hKs
    rw [hP.Yo_eq] at hKs
    exact hc k K' hK' hKs
end SystemPullback
end GroundTheory.Heights₂.Heights.AnalyticLimit
