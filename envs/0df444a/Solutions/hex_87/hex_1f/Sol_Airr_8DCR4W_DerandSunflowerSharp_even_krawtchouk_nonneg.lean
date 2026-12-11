-- Prove2me | solution 1 for Airr_8DCR4W.DerandSunflowerSharp.even_krawtchouk_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T08:13:00.502728+00:00
-- url     : https://prove2.me/submissions/fcc5547e-f18e-4530-ab65-8a9f02cf62b1

import Mathlib
import Definitions.hex_cb.hex_6c.Def_DerandSunflowerSharp_8DCR4W

open Airr_8DCR4W.DerandSunflowerSharp Airr_8DCR4W.DerandSunflowerSharp.RatQ Airr_8DCR4W DerandSunflowerSharp RatQ

theorem solution (a b : Int) (k : Nat) (xs : List Bool) :
    0 ≤ krawPoly a b k xs * krawPoly a b k xs := mul_self_nonneg _
