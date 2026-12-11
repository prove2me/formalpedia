-- Prove2me | solution 1 for Airr_8DCR4W.DerandSunflowerSharp.muSum_zero
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T08:03:55.688587+00:00
-- url     : https://prove2.me/submissions/cbf433d7-5969-44f7-907a-7cd087dd9248

import Definitions.hex_cb.hex_6c.Def_DerandSunflowerSharp_8DCR4W
import Theorems.hex_dc.hex_36.Thm_Airr_8DCR4W_DerandSunflowerSharp_muSum_const

open Airr_8DCR4W.DerandSunflowerSharp Airr_8DCR4W.DerandSunflowerSharp.RatQ Airr_8DCR4W DerandSunflowerSharp RatQ

theorem solution (a b : Int) :
    ∀ m : Nat, muSum a b m (fun _ => 0) = 0 := by
  intro m
  rw [muSum_const, Int.mul_zero]
