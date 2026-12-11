-- Prove2me | solution 1 for DephasingAugmentedBsm.thm05_lsigma_exact_absm_collapse
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T20:05:12.995527+00:00
-- url     : https://prove2.me/submissions/cb1a3648-fc5a-43f5-a560-cd5555f31215

import Definitions.hex_d2.hex_1d.Def_DephasingAugmentedAsymmetricBsm_8GM9P2

open DephasingAugmentedBsm DephasingAugmentedBsm.Mat2

theorem solution (pw Sig kap : Int) :
    -- Cleared numerator of `(3 - 2*kap)*(1 + phi_w * S_w / (3 - 2*kap)) - 2*(1 - pw)*(1 + phi_w * S_w / (3 - 2*kap) + 2*pw^2 * S_w / (3 - 2*kap))`
    -- Using `S_w = (Sig*pw - 1)/pw`, cleared by `pw`:
    -- Let `den = pw*(3 - 2*kap) + pw*(3 - 2*pw - 2*kap)*(Sig*pw - 1)`
    -- and `num = (3 - 2*kap)*den - 2*(1 - pw)*(den + 2*pw^2*(Sig*pw - 1))`.
    let den := pw * (3 - 2 * kap) + pw * (3 - 2 * pw - 2 * kap) * (Sig * pw - 1)
    let num := (3 - 2 * kap) * den - 2 * (1 - pw) * (den + 2 * pw ^ 2 * (Sig * pw - 1))
    den = pw ^ 2 * (3 * Sig - 2 * Sig * kap - 2 * Sig * pw + 2) ∧
    num = pw ^ 2 * (3 - 2 * kap) * (Sig + 2 - 2 * Sig * kap) := by
  constructor <;> grind
