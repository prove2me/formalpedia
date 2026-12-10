-- Prove2me | solution 1 for Mata2024.Bridges.mataClineToNoba
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T19:00:12.316391+00:00
-- url     : https://prove2.me/submissions/0821550d-bff3-4ed0-b6a4-27ba23c2f645

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution (f d e : ℝ→ℝ) (hm : Measurable d)
    (h : Mata2024.Cline1 f d) :
    Noba2021.Cline1 f d ∧ (Mata2024.Cline2 f d e → Noba2021.Cline2 f d e) := by
  obtain ⟨hf,hcd,hdf,hG⟩ := h
  have hD : Noba2021.DensityOn f d (Ioi 0) := by
    refine ⟨hm,?_,?_⟩
    · intro x hx
      have hx' : 0<x := hx
      have HD := (hcd x hx).continuousAt (Ioi_mem_nhds hx')
      have H := HD.eventually (Metric.ball_mem_nhds (d x) one_pos)
      obtain ⟨r,hr,hB⟩ := Metric.mem_nhds_iff.mp H
      refine ⟨r,‖d x‖+1,hr,?_⟩
      intro y hy
      have hyb : y ∈ Metric.ball x r := by
        rw [Metric.mem_ball,Real.dist_eq]
        exact abs_lt.mpr ⟨by linarith [hy.2.1],by linarith [hy.2.2]⟩
      have HB := hB hyb
      change dist (d y) (d x) < 1 at HB
      rw [Real.dist_eq] at HB
      rw [← Real.norm_eq_abs]
      linarith [norm_sub_norm_le (d y) (d x),show ‖d y-d x‖<1 by simpa only [Real.norm_eq_abs] using HB]
    · intro x hx y hy hxy
      have hS : Icc x y ⊆ Ioi (0:ℝ) := fun s hs => (mem_Ioi.mp hx).trans_le hs.1
      have hI : IntervalIntegrable d volume x y :=
        (hcd.mono hS).intervalIntegrable_of_Icc hxy
      refine ⟨hI,?_⟩
      exact (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hxy hf.continuousOn
        (fun z hz => hdf z ((mem_Ioi.mp hx).trans hz.1)) hI).symm
  have hn : Noba2021.Cline1 f d := ⟨hf,hD,hG⟩
  exact ⟨hn,fun hu => ⟨hn,hu.2.1,hu.2.2.1,hu.2.2.2.1⟩⟩
