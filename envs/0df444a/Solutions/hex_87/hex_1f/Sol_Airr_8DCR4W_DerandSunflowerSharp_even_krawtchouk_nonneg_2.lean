-- Prove2me | solution 2 for Airr_8DCR4W.DerandSunflowerSharp.even_krawtchouk_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T22:34:04.855562+00:00
-- url     : https://prove2.me/submissions/9f906a49-8e09-4731-9797-66a9154e020a

import Definitions.hex_cb.hex_6c.Def_DerandSunflowerSharp_8DCR4W
import Theorems.hex_22.hex_5b.Thm_Airr_8DCR4W_DerandSunflowerSharp_int_mul_self_nonneg

open Airr_8DCR4W.DerandSunflowerSharp Airr_8DCR4W.DerandSunflowerSharp.RatQ Airr_8DCR4W DerandSunflowerSharp RatQ

theorem solution (a b : Int) (k : Nat) (xs : List Bool) :
    0 ≤ krawPoly a b k xs * krawPoly a b k xs :=
  int_mul_self_nonneg (krawPoly a b k xs)
