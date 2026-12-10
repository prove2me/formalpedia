-- Prove2me | solution 1 for Mata2024.Bridges.densityReplaceInteriorAndBoundary
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T19:01:04.467986+00:00
-- url     : https://prove2.me/submissions/3f273ca3-7782-489b-b08e-8d12b5a24574

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory Set Filter Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution (d e c : ℝ→ℝ) (b : ℝ) (hb : 0 < b)
    (hE : DensityOn d e (Ioi 0))
    (hEc : ∀ᵐ x ∂volume.restrict (Ioi (0:ℝ)), ContinuousWithinAt e (Ioi 0) x)
    (hc : ContinuousOn c (Ioi 0))
    (he : c =ᵐ[volume.restrict (Ioo (0:ℝ) b)] e)
    (hoe : ∀ x>b,e x=0) :
    ∃ E : ℝ→ℝ, DensityOn d E (Ioi 0) ∧
      (∀ᵐ x ∂volume.restrict (Ioi (0:ℝ)), ContinuousWithinAt E (Ioi 0) x) ∧
      (∀ x∈Ioc 0 b,E x=c x) ∧ ∀ x>b,E x=0 := by
  classical
  let S := Ioc (0:ℝ) b
  let E := S.piecewise c e
  have E1 (x : ℝ) (hx : x∈S) : E x=c x := if_pos hx
  have E2 (x : ℝ) (hx : x∉S) : E x=e x := if_neg hx
  have hm : Measurable E := by
    refine measurable_of_restrict_of_restrict_compl (s := S) (by exact measurableSet_Ioc) ?_ ?_
    · have hC : Continuous (fun x : S => c x) :=
        continuousOn_iff_continuous_restrict.mp (hc.mono (fun _ hx => hx.1))
      change Measurable (fun x : S => E x)
      rw [show (fun x : S => E x) = (fun x : S => c x) from funext (fun x => E1 x x.2)]
      exact hC.measurable
    · change Measurable (fun x : (Sᶜ : Set ℝ) => E x)
      rw [show (fun x : (Sᶜ : Set ℝ) => E x) = (fun x : (Sᶜ : Set ℝ) => e x) from funext (fun x => E2 x x.2)]
      exact hE.1.comp measurable_subtype_coe
  have H := (ae_restrict_iff' measurableSet_Ioo).mp he
  have hb' : ∀ᵐ x ∂(volume : Measure ℝ), x≠b :=
    measure_eq_zero_iff_ae_notMem.mp (measure_singleton b)
  have heq : E =ᵐ[volume] e := by
    filter_upwards [H,hb'] with x h hx
    by_cases hS : x∈S
    · exact (E1 x hS).trans (h ⟨hS.1,lt_of_le_of_ne hS.2 hx⟩)
    · exact E2 x hS
  refine ⟨E,⟨hm,?_,?_⟩,?_,E1,fun x hx => (E2 x (fun h => hx.not_ge h.2)).trans (hoe x hx)⟩
  · intro x hx
    obtain ⟨r,C,hr,hB⟩ := hE.2.1 x hx
    have H := ((hc x hx).continuousAt (Ioi_mem_nhds (mem_Ioi.mp hx))).eventually
      (Metric.ball_mem_nhds (c x) one_pos)
    obtain ⟨s,hs,hS⟩ := Metric.mem_nhds_iff.mp H
    refine ⟨min r s,max C (‖c x‖+1),lt_min hr hs,?_⟩
    intro y hy
    have hy' : |y-x| < min r s := abs_lt.mpr ⟨by linarith [hy.2.1],by linarith [hy.2.2]⟩
    by_cases h : y∈S
    · rw [E1 y h,← Real.norm_eq_abs]
      have hp := hS (show y∈Metric.ball x s by
        rw [Metric.mem_ball,Real.dist_eq]
        exact hy'.trans_le (min_le_right _ _))
      have hh : ‖c y-c x‖ < 1 := by
        change dist (c y) (c x)<1 at hp
        simpa only [Real.dist_eq,Real.norm_eq_abs] using hp
      exact (show ‖c y‖ ≤ ‖c x‖+1 by linarith [norm_sub_norm_le (c y) (c x)]).trans (le_max_right _ _)
    · rw [E2 y h]
      have hR : |y-x|<r := hy'.trans_le (min_le_left _ _)
      exact (hB y ⟨hy.1,⟨by linarith [(abs_lt.mp hR).1],by linarith [(abs_lt.mp hR).2]⟩⟩).trans
        (le_max_left _ _)
  · intro x hx y hy hxy
    obtain ⟨hI,hJ⟩ := hE.2.2 x hx y hy hxy
    have he' : e =ᵐ[volume.restrict (uIoc x y)] E := ae_restrict_le heq.symm
    refine ⟨hI.congr_ae he',hJ.trans (intervalIntegral.integral_congr_ae_restrict he')⟩
  · filter_upwards [hEc,(ae_restrict_le hb' : ∀ᵐ x ∂volume.restrict (Ioi (0:ℝ)), x≠b),ae_restrict_mem measurableSet_Ioi] with x ho hne hx
    rcases lt_or_gt_of_ne hne with hl|hr
    · refine (hc x hx).congr_of_eventuallyEq_of_mem ?_ hx
      filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (Iic_mem_nhds hl)] with y hy hy'
      exact E1 y ⟨hy,hy'⟩
    · refine ho.congr_of_eventuallyEq_of_mem ?_ hx
      filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hr)] with y hy
      exact E2 y (fun h => (mem_Ioi.mp hy).not_ge h.2)
