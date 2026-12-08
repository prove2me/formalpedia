-- Prove2me | solution 1 for Noba2018.Periodic.second_deriv_positive_compact_average
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T20:31:04.312224+00:00
-- url     : https://prove2.me/submissions/516e1c5e-cc3d-44aa-b13f-959c9a6ad96e

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Mathlib
import Theorems.hex_18.hex_ef.Thm_Noba2018_Periodic_deriv_positive_compact_average
open MeasureTheory ProbabilityTheory Filter Set Metric ContinuousLinearMap AvramDividend.Classical
open scoped NNReal ENNReal Convolution Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false

open Noba2018.Periodic
theorem solution
    (μ : Measure ℝ) [IsFiniteMeasure μ] (a b x : ℝ)
    (hμ : ∀ᵐ s ∂μ, s ∈ Icc a b) (hx : 0 < x+a)
    (f : ℝ → ℝ) (hf : ContDiffOn ℝ 2 f (Ioi 0)) :
    iteratedDeriv 2 (fun y => ∫ s, f (y+s) ∂μ) x =
      ∫ s, iteratedDeriv 2 f (x+s) ∂μ := by
  have he : deriv (fun y => ∫ s, f (y+s) ∂μ) =ᶠ[𝓝 x]
      (fun y => ∫ s, deriv f (y+s) ∂μ) := by
    have H : ∀ᶠ y in 𝓝 x, 0 < y+a :=
      (continuous_id.add continuous_const).continuousAt.eventually (Ioi_mem_nhds hx)
    exact H.mono fun y hy => deriv_positive_compact_average μ a b y hμ hy f (hf.of_le (by norm_num))
  have hdf : ContDiffOn ℝ 1 (deriv f) (Ioi 0) := hf.deriv_of_isOpen isOpen_Ioi (by norm_num)
  simp only [show (2 : ℕ) = 1+1 from rfl,iteratedDeriv_succ,iteratedDeriv_zero]
  rw [he.deriv_eq]
  exact deriv_positive_compact_average μ a b x hμ hx (deriv f) hdf
