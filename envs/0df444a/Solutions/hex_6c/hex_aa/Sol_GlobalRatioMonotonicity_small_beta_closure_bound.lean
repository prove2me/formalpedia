-- Prove2me | solution 1 for GlobalRatioMonotonicity.small_beta_closure_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T19:34:04.355509+00:00
-- url     : https://prove2.me/submissions/bc8304ab-7a36-47da-9c61-bddcc001a812

import Definitions.hex_ab.hex_10.Def_GlobalRatioMonotonicity_84B8TM
import Theorems.hex_6c.hex_25.Thm_GlobalRatioMonotonicity_rat_sq_nonneg

open GlobalRatioMonotonicity

theorem solution {k : Rat} (hk0 : 0 < k) (hk : k ≤ 1 / 40) :
    0 < (1 - (1 : Rat) / 1000000) - (71 / 100 : Rat) * (k * k * k * k) := by
  have hk2 : k * k ≤ (1 / 40 : Rat) * (1 / 40) := by
    have h1 : 0 ≤ k := Rat.le_of_lt hk0
    have hdiff : 0 ≤ ((1 / 40 : Rat) - k) * ((1 / 40 : Rat) + k) :=
      Rat.mul_nonneg (by grind) (by grind)
    grind
  have hk2_nn : 0 ≤ k * k := rat_sq_nonneg k
  have hk4 : (k * k) * (k * k) ≤ ((1 / 40 : Rat) * (1 / 40)) * ((1 / 40 : Rat) * (1 / 40)) := by
    have hdiff : 0 ≤ ((1 / 1600 : Rat) - k * k) * ((1 / 1600 : Rat) + k * k) :=
      Rat.mul_nonneg (by grind) (by grind)
    grind
  grind
