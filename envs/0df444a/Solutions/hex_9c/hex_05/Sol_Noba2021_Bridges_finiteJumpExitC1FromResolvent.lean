-- Prove2me | solution 1 for Noba2021.Bridges.finiteJumpExitC1FromResolvent
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T16:09:14.129934+00:00
-- url     : https://prove2.me/submissions/196613b2-edf5-4b8f-b2d7-6aacb00e22da

import Theorems.hex_d7.hex_33.Thm_Noba2021_Bridges_killedKernelConvolutionC1
import Theorems.hex_73.hex_df.Thm_Noba2021_Bridges_scaleKernelPrimitive
import Theorems.hex_6e.hex_99.Thm_Noba2021_Bridges_finiteJumpAveragedPayoff
import Mathlib
open MeasureTheory Set Filter
open scoped Topology ContDiff
set_option autoImplicit false

theorem solution (μ : Measure ℝ) [IsProbabilityMeasure μ] (a b r : ℝ) (ha : 0 < a)
    (F B W : ℝ → ℝ)
    (hmon : Monotone F ∨ Antitone F) (hrange : ∀ t, F t ∈ Icc 0 1)
    (hB : ContDiffOn ℝ 1 B (Ioo 0 a))
    (hW : ContDiffOn ℝ 1 W (Ioi 0)) (hWmon : Monotone W) (hWc : Continuous W)
    (hWneg : ∀ x ≤ 0, W x = 0)
    (hR : ∀ x ∈ Ioo 0 a, F x = B x+b*W x -
      r*(∫ y : ℝ, ((Ioo 0 a).indicator (fun z => ∫ u, F (z+u) ∂μ) y)*W (x-y))) :
    ContDiffOn ℝ 1 F (Ioo 0 a) := by
  let f := (Ioc 0 a).indicator (deriv W)
  let g := (Ioo 0 a).indicator (fun y => ∫ z, F (y+z) ∂μ)
  obtain ⟨hg,hgB,hgC⟩ := Noba2021.Bridges.finiteJumpAveragedPayoff μ F hmon hrange a
  obtain ⟨hf,hfi,hfW⟩ := Noba2021.Bridges.scaleKernelPrimitive W a ha hWmon hWc hWneg
    (fun x hx => (hW.differentiableOn_one x hx).differentiableAt (Ioi_mem_nhds hx))
  let E : Set ℝ := {x | ¬ ContinuousAt g x}
  have hK := Noba2021.Bridges.killedKernelConvolutionC1 f g W a hf hfi hg 1 hgB E hgC
    (fun x hx => by
      by_contra hn
      exact hx hn) (fun x hx y hy => hfW x hx y (by
        contrapose! hy
        exact indicator_of_notMem hy _))
  have hb : ContDiffOn ℝ 1 (fun _ : ℝ => b) (Ioo 0 a) := contDiffOn_const
  have hr : ContDiffOn ℝ 1 (fun _ : ℝ => r) (Ioo 0 a) := contDiffOn_const
  have H := hB.add (hb.mul (hW.mono (fun _ hx => hx.1)))
  exact (H.sub (hr.mul hK)).congr (fun x hx => (hR x hx))

