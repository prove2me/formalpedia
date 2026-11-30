-- Prove2me | solution 2 for ErlerGross.kappaIntegrand_norm_bound
-- status  : ACCEPTED   (prove)
-- author  : @Eyal1990
-- created : 2026-09-26T12:42:54.002986+00:00
-- url     : https://prove2.me/submissions/1494a594-b3b1-4d90-8a85-f5fa3bac903f

import Mathlib
import Definitions.hex_95.hex_31.Def_ErlerGross_defs
import Theorems.hex_49.hex_57.Thm_ErlerGross_kappaIntegrand_hyperbolic_majorant
import Theorems.hex_4c.hex_a4.Thm_ErlerGross_kappaIntegrand_majorant_decay

open Real

theorem solution :
    forall kappa : Real, abs (ErlerGross.kappaIntegrand kappa) <=
      (1 + abs kappa) ^ (-2 : Real) := by
  intro kappa
  exact le_trans (ErlerGross.kappaIntegrand_hyperbolic_majorant kappa)
    (ErlerGross.kappaIntegrand_majorant_decay kappa)
