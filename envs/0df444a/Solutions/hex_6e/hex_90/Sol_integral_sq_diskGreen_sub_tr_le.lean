-- Prove2me | solution 1 for integral_sq_diskGreen_sub_tr_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:10:20.408513+00:00
-- url     : https://prove2.me/submissions/7f18dcb4-92ef-453f-bb23-da4d9470502f

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_2b.hex_f7.Thm_IsHelmholtzOn_sub
public import Theorems.hex_4a.hex_77.Thm_continuous_diskGreenTr
public import Theorems.hex_c8.hex_18.Thm_abs_diskGreen_sub_tr_le

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped ComplexConjugate InnerProductSpace
theorem _root_.solution {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    IntegrableOn (fun η => (diskGreen w η - diskGreenTr t w η) ^ 2) (ball 0 1) ∧
    ∫ η in ball (0 : ℂ) 1, (diskGreen w η - diskGreenTr t w η) ^ 2 ≤
      (∫ y in ball (0 : ℂ) t, Real.log ‖y‖ ^ 2) / π ^ 2 := by
  set h : ℂ → ℝ := (ball w t).indicator (fun η => Real.log ‖w - η‖ ^ 2 / π ^ 2)
  have hhi : Integrable h := by
    refine (integrable_indicator_iff measurableSet_ball).2 ?_
    exact (integrableOn_ball_sub (integrableOn_ball_log_norm_sq t) w).div_const _
  have hm : AEStronglyMeasurable (fun η => (diskGreen w η - diskGreenTr t w η) ^ 2) (volume.restrict (ball (0 : ℂ) 1)) := by
    refine Measurable.aestronglyMeasurable ?_
    have h1 := measurable_diskGreen_left w
    have h2 : Measurable (diskGreenTr t w) :=
      (continuous_diskGreenTr ht0).comp (Continuous.prodMk_right w) |>.measurable
    exact (h1.sub h2).pow_const 2
  have hae : ∀ᵐ η ∂(volume.restrict (ball (0 : ℂ) 1)), ‖(diskGreen w η - diskGreenTr t w η) ^ 2‖ ≤ h η := by
    have h1 := ae_restrict_of_ae (μ := volume) (s := ball (0 : ℂ) 1) (ae_ne_point w)
    filter_upwards [h1, ae_restrict_mem measurableSet_ball] with η hη hηD
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
    have hb := abs_diskGreen_sub_tr_le ht1 hw (mem_ball_zero_iff.1 hηD).le (Ne.symm hη)
    by_cases hm : η ∈ ball w t
    · rw [indicator_of_mem hm] at hb
      simp only [h, indicator_of_mem hm]
      calc |diskGreen w η - diskGreenTr t w η| ^ 2 ≤ (|Real.log ‖w - η‖| / π) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) hb 2
        _ = _ := by rw [div_pow, sq_abs]
    · rw [indicator_of_notMem hm] at hb
      simp only [h, indicator_of_notMem hm]
      have := abs_nonpos_iff.1 hb
      rw [this]; simp
  have hint : IntegrableOn (fun η => (diskGreen w η - diskGreenTr t w η) ^ 2) (ball 0 1) :=
    Integrable.mono' hhi.integrableOn hm hae
  refine ⟨hint, ?_⟩
  calc ∫ η in ball (0 : ℂ) 1, (diskGreen w η - diskGreenTr t w η) ^ 2 ≤ ∫ η in ball (0 : ℂ) 1, h η :=
        setIntegral_mono_ae_restrict hint hhi.integrableOn
          (by filter_upwards [hae] with η hη; exact (le_abs_self _).trans (by simpa using hη))
    _ ≤ ∫ η, h η := by
        refine setIntegral_le_integral hhi (Eventually.of_forall fun η => ?_)
        simp only [h]; exact indicator_nonneg (fun _ _ => by positivity) _
    _ = ∫ η in ball w t, Real.log ‖w - η‖ ^ 2 / π ^ 2 := integral_indicator measurableSet_ball
    _ = (∫ y in ball (0 : ℂ) t, Real.log ‖y‖ ^ 2) / π ^ 2 := by
        rw [integral_div, setIntegral_ball_sub (fun y => Real.log ‖y‖ ^ 2) w t]
