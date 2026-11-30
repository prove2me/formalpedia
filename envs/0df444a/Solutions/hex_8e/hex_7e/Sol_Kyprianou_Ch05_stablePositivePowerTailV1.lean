-- Prove2me | solution 1 for Kyprianou.Ch05.stablePositivePowerTailV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T16:14:08.963448+00:00
-- url     : https://prove2.me/submissions/2bda5e2d-f2ab-447a-8dc7-8f28b3a16dc8

import Mathlib
open MeasureTheory Set Filter
open scoped NNReal ENNReal
set_option autoImplicit false

/-- Integrate the shifted stable Levy power tail. -/
theorem solution (alpha y : Real) (ha : 0 < alpha) (hy : 0 < y) :
    (∫⁻ u in Ioi (0 : Real), ENNReal.ofReal ((y+u) ^ (-1-alpha)) ∂volume) =
      ENNReal.ofReal (y ^ (-alpha) / alpha) := by
  have hp := measurePreserving_add_left (volume : Measure Real) y
  have hpre : (fun u : Real => y+u) ⁻¹' Ioi y = Ioi 0 := by
    ext u
    simp
  have hm : Measurable (fun t : Real => ENNReal.ofReal (t ^ (-1-alpha))) := by fun_prop
  rw [← hpre, hp.setLIntegral_comp_preimage measurableSet_Ioi hm]
  have hi : IntegrableOn (fun t : Real => t ^ (-1-alpha)) (Ioi y) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) hy
  have hnn : 0 ≤ᵐ[volume.restrict (Ioi y)] (fun t : Real => t ^ (-1-alpha)) := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
    exact Real.rpow_nonneg (hy.le.trans ht.le) _
  rw [← ofReal_integral_eq_lintegral_ofReal hi hnn,
    integral_Ioi_rpow_of_lt (by linarith : -1-alpha < -1) hy,
    show -1-alpha+1 = -alpha by ring]
  congr 1
  ring
