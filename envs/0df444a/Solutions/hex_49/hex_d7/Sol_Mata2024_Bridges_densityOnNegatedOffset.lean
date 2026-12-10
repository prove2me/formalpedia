-- Prove2me | solution 1 for Mata2024.Bridges.densityOnNegatedOffset
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T18:50:36.881702+00:00
-- url     : https://prove2.me/submissions/f6fb56ce-0d22-417d-9ff3-1f62a1567d70

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory Set Filter Mata2024
open scoped Topology
noncomputable section
set_option autoImplicit false

theorem solution (h d : ℝ→ℝ) (S : Set ℝ) (β : ℝ)
    (hD : DensityOn h d S)
    (hC : ∀ᵐ x ∂volume.restrict S,ContinuousWithinAt d S x) :
    DensityOn (fun x => β-h x) (fun x => -d x) S ∧
      ∀ᵐ x ∂volume.restrict S, ContinuousWithinAt (fun x => -d x) S x := by
  refine ⟨⟨hD.1.neg,?_,?_⟩,hC.mono (fun _ h => h.neg)⟩
  · intro x hx
    obtain ⟨ε,C,hε,hB⟩ := hD.2.1 x hx
    exact ⟨ε,C,hε,fun y hy => by simpa only [abs_neg] using hB y hy⟩
  · intro x hx y hy hxy
    obtain ⟨hI,hJ⟩ := hD.2.2 x hx y hy hxy
    refine ⟨hI.neg,?_⟩
    rw [intervalIntegral.integral_neg,← hJ]
    ring
