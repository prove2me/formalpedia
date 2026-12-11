-- Prove2me | solution 1 for Mata2024.Bridges.discountedAffineTimeIntegrable
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-10T20:49:29.993677+00:00
-- url     : https://prove2.me/submissions/86e70448-8d8c-4adf-8ac8-664aa6341527

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal NNReal Topology
set_option autoImplicit false


theorem solution (q : ℝ) (hq : 0 < q) :
    IntegrableOn (fun t : ℝ => Real.exp (-q*t)*(1+t)) (Ici 0) := by
  rw [integrableOn_Ici_iff_integrableOn_Ioi]
  have h1 := exp_neg_integrableOn_Ioi 0 hq
  have h2 := integrableOn_rpow_mul_exp_neg_mul_rpow (s := 1) (p := 1) (by norm_num) one_pos hq
  simp only [Real.rpow_one] at h2
  refine (h1.add h2).congr_fun (fun t _ => by simp only [Pi.add_apply]; ring) measurableSet_Ioi
