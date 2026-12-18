-- Prove2me | solution 1 for CarbonPricingTraffic.corollary_3_1_threshold_step
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T23:20:44.865001+00:00
-- url     : https://prove2.me/submissions/9e1b0064-3a3f-4f8c-8be4-cbe0453d8233

import Mathlib
import Theorems.hex_ac.hex_e9.Thm_CarbonPricingTraffic_theorem_3_3_min_paths

open CarbonPricingTraffic in
theorem solution (τlo τhi gs gc l τp τq gp : ℝ)
    (hτp : τp ∈ Set.Icc τlo τhi) (hτq : τq ∈ Set.Icc τlo τhi) (hgap : gs < gc)
    (hgp : gp = gs ∨ gc ≤ gp) (hl : (τhi - τlo) / (gc - gs) < l)
    (heq : τp + l * gp ≤ τq + l * gs) : gp = gs := by
  rcases hgp with h | h
  · exact h
  · exfalso
    exact (theorem_3_3_min_paths).1 τp τq gp gs l (τhi - τlo) (gc - gs) (by linarith)
      (by linarith) (by linarith [hτq.2, hτp.1]) (by linarith [hτp.1, hτp.2]) hl heq
