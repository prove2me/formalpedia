-- Prove2me | solution 1 for Kyprianou.Ch05.stableScaledDensityRectV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T16:26:44.31916+00:00
-- url     : https://prove2.me/submissions/80125c6b-0420-4f43-a5b2-87bcb17f7a97

import Theorems.hex_dd.hex_dd.Thm_Kyprianou_Ch05_positiveDilationDoubleSetLIntegralV1
import Theorems.hex_9a.hex_a8.Thm_Kyprianou_Ch05_stableDensityDilationPointwiseV1
import Mathlib
open MeasureTheory Set Filter
open scoped NNReal ENNReal
set_option autoImplicit false

/-- Scale invariance of stable density integrals over rectangles. -/
theorem solution (alpha x : Real) (hx : 0 < x) (A B : Set Real)
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hAp : A ⊆ Ioi 0)
    (hBp : B ⊆ Ioc 0 1) :
    (∫⁻ u in (fun u : Real => u/x) ⁻¹' A, ∫⁻ y in (fun y : Real => y/x) ⁻¹' B,
      ENNReal.ofReal ((alpha * Real.sin (Real.pi*alpha) / Real.pi) *
        (x-y) ^ (alpha-1) * (y+u) ^ (-1-alpha))) =
    ∫⁻ u in A, ∫⁻ y in B,
      ENNReal.ofReal ((alpha * Real.sin (Real.pi*alpha) / Real.pi) *
        (1-y) ^ (alpha-1) * (y+u) ^ (-1-alpha)) := by
  let k : Real × Real → ENNReal := fun p => ENNReal.ofReal
    ((alpha * Real.sin (Real.pi*alpha) / Real.pi) *
      (x-p.2) ^ (alpha-1) * (p.2+p.1) ^ (-1-alpha))
  have hk : Measurable k := by fun_prop
  change (∫⁻ u in (fun u : Real => u/x) ⁻¹' A,
    ∫⁻ y in (fun y : Real => y/x) ⁻¹' B, k (u,y)) = _
  rw [Kyprianou.Ch05.positiveDilationDoubleSetLIntegralV1 x hx k hk A B hA hB]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) hA] with u hu
  apply lintegral_congr_ae
  have hn : ∀ᵐ y ∂(volume : Measure Real), y ≠ 1 := by
    rw [ae_iff]
    simp
  filter_upwards [ae_restrict_mem (μ := volume) hB, ae_restrict_of_ae hn] with y hy hne
  exact Kyprianou.Ch05.stableDensityDilationPointwiseV1 alpha x u y hx
    (hAp hu) (hBp hy).1 (lt_of_le_of_ne (hBp hy).2 hne)
