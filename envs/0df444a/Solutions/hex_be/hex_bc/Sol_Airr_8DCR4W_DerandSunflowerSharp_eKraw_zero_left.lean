-- Prove2me | solution 1 for Airr_8DCR4W.DerandSunflowerSharp.eKraw_zero_left
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T08:04:28.603144+00:00
-- url     : https://prove2.me/submissions/4d73aec9-bc15-4dd9-86b7-30f20efa46a0

import Definitions.hex_cb.hex_6c.Def_DerandSunflowerSharp_8DCR4W

open Airr_8DCR4W.DerandSunflowerSharp Airr_8DCR4W.DerandSunflowerSharp.RatQ Airr_8DCR4W DerandSunflowerSharp RatQ

theorem solution (a b : Int) : ∀ l : List Bool, eKraw a b 0 l = 1
  | [] => rfl
  | _ :: _ => rfl
