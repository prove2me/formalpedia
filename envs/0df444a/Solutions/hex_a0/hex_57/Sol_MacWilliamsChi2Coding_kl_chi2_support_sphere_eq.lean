-- Prove2me | solution 1 for MacWilliamsChi2Coding.kl_chi2_support_sphere_eq
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T19:38:16.852832+00:00
-- url     : https://prove2.me/submissions/b370408d-4e69-44c5-a074-2065c32e1899

import Definitions.hex_38.hex_0c.Def_MacWilliamsChi2CodingCore_9Y783W

open MacWilliamsChi2Coding MacWilliamsChi2Coding.Q

theorem solution (A_w nu_w : Nat) (hconst : A_w * 1 = 1 * nu_w) :
    A_w = nu_w := by
  omega
