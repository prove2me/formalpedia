-- Prove2me | solution 1 for GKSLClosureThermalRicci.heat_bath_d3_gibbs_factorization_and_bracket
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T14:05:11.257526+00:00
-- url     : https://prove2.me/submissions/9ffbbe00-8c0a-43a5-89a7-6c7e7fb83017

import Definitions.hex_d0.hex_80.Def_GKSLClosureThermalRicci_88AVC0

open GKSLClosureThermalRicci

theorem solution (x : Int) :
    let P_hb (p q : Int) :=
      p * p * p * p * p + 3 * p * p * p * p * q + 7 * p * p * p * q * q
      + p * p * q * q * q + 3 * p * q * q * q * q - q * q * q * q * q
    (N_hb 1 x (x * x) = x * x * (x + 1) * (x * x * x * x * x + 3 * x * x * x * x + 7 * x * x * x + x * x + 3 * x - 1)) ∧
    (P_hb 13 50 < 0) ∧ (0 < P_hb 27 100) := by
  refine ⟨by simp only [N_hb]; grind, by decide, by decide⟩
